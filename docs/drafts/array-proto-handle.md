# Built-in `ArrayProto` Handle and Demand-Driven Array Methods

## The existing mechanism this extends

TScert represents built-in array contracts through four existing mechanisms:
- `NormalGraph.builtins` (`ArrayBuiltins ι`: `proto`, `unknown`, `keys`) and `arrayInvariant` in [PositiveGraphs.lean](../../lean/Verification/Types/PositiveGraphs.lean) ([POSITIVE-TYPES.md](../POSITIVE-TYPES.md)),
- `RowTable` (`encodeBoundedRowTableWithMap`, `rowRegionBounded`) and `StoreMaps.matchStores` (`BuiltinsRel`) in [InterfaceRows.lean](../../lean/Verification/Source/Claims/InterfaceRows.lean) and [StoreMaps.lean](../../lean/Verification/Types/StoreMaps.lean) ([SINGLE-PASS-THEOREM.md](../SINGLE-PASS-THEOREM.md)),
- `KeyDemand` and `demandedSpecEntries` in [array-prototype.mts](../../tools/array-prototype.mts) and [declaration-graph.mts](../../tools/declaration-graph.mts) (already used for `StringProto`, `NumberProto`, `BigIntProto`, `BooleanProto`, and `FunctionProto`),
- `DeclarationIndex.slice` in [GroupProjection.lean](../../lean/Verification/Source/GroupProjection.lean) and [UnitCheck.lean](../../lean/Verification/Source/UnitCheck.lean).

### Current mechanism (pseudo-code)

```text
tools/parse:
  if file has array, tuple, or import:
    emit ArrayProto with ALL 29 methods from arrays.d.ts (+ StringConvertible + Iterator family)
UnitCheck.projectUnit:
  readBuiltins := pm.hasArrayProto || any certified callee has builtins
  DeclarationIndex.slice inserts full ArrayProto (261 KB) into every unit's UnitInput
EquationLowering.source:
  lowers all 29 ArrayProto methods into a fresh EquationStore per unit (338 GraphRows)
  sets s.excluded := fields(ArrayProto) ∪ {constructor, then, toJSON}
InterfaceRows.encodeBoundedRowTableWithMap:
  rowRegionBounded seeds BFS with interfaceRoots ++ b.proto ++ b.unknown
  walks all 338 rows reachable from ArrayProto and serializes them (234 KB) per unit
StoreMaps.matchStores:
  BuiltinsRel requires structural isomorphism of r.proto and r'.proto (all 338 rows) per unit & per certified callee
```

### Concrete example on the current mechanism

```ts
function len(x: string): number { return x.length; }
export function greet(name: string): number { return len("hello, " + name); }
export function mk(x: number): number[] { return [x]; }
```

- `parse` emits 272 KB of declarations (`ArrayProto` alone is 261.8 KB, 30 fields).
- `len` (touches no arrays) receives 285 KB `UnitInput`, lowers 338 `ArrayProto` rows, publishes a 340-row (234 KB) `RowTable`, and spends 1.94M heartbeats (51 ms CPU) instead of 26.9k hb (2 ms).
- `mk` (allocates `[x]`, calls 0 array methods) publishes 342 rows (235 KB) and spends 2.23M hb (62 ms).
- A caller calling 4 certified callees embeds `4 × 234 KB` of `RowTable`s in `UnitInput` and decodes/matches all 340 rows per callee.

### Proposed change

1. **Built-in prototype row (`GraphRow.proto`) and host family (`NormalGraph.protoFam`):**
   Add `GraphRow.proto (clauses : List (Clause Operand))` (corresponding to `NormalGraph.protos : ι → Option (List (Clause (List ι)))`) and semantic-only `NormalGraph.protoFam : ValueFamily`.
   - Meaning of a `.proto cs` row: `G.protoFam.1 n W v ∧ ∀ c ∈ cs, rowSem G (builtinValues G) (builtinValues G) ... c n W v` (closed at `builtinsAt`, independent of scheme assignment `η`).
   - Because `G.plain i = false` for a `.proto` row, no structural record `{ x: 1 }` can subtype it; reflexivity (`[proto] <: [proto]`) holds in O(1) via `diffLabels`; and reading fields out of `proto` (`Rule.readProto` via `RepresentsProto`, `ProtoHolds` via `viewOf` / `expandProto`) is sound for every `protoFam`.
   - Under `G.ProtoSound` (the host's `protoFam` satisfies the unit's demanded clauses `cs`, the existing trust obligation for `arrays.d.ts`), every `.proto` row denotes `G.protoFam` regardless of which subset of methods `cs` lists.
2. **Opaque 1-row handle in `RowTable` and O(1) `BuiltinsRel` in `StoreMaps`:**
   - `rowRegion` / `rowRegionBounded` do not traverse out of `.proto` rows (`PositiveRules.reads` on a `.proto` row is `[]`).
   - `encodeRowTableWithMap` / `encodeBoundedRowTableWithMap` emit every `.proto _` row as `.proto []` (1 row, 0 methods, unconditionally `ProtoSound`).
   - `StoreMap` requires `(G.protos i).isSome = (H.protos (φ i)).isSome`, `H.protoFam = G.protoFam`, `G.ProtoSound`, and `H.ProtoSound`, linking any two units with different demanded method subsets in O(1) for `proto`, while still checking `r'.keys = r.keys` and `r.unknown`.
3. **Fixed excluded keys + demand-driven `ArrayProto` in `tools/` and `GroupProjection`:**
   - `ArrayProto` carries the fixed 33 `excludedKeys` explicitly so `ArrayBuiltins.keys` and `arrayExcludedKeys` are independent of which methods are demanded.
   - `tools/declaration-graph.mts` filters `arraySpec` via `KeyDemand` / `demandedSpecEntries` (member accesses, `for...of`, string conversion hooks, and interface/object target keys such as `Iterable`).
   - `DeclarationIndex.slice` trims `ArrayProto`'s `fields` per unit to the keys that unit's code and declarations mention (while preserving `excludedKeys`).

### Concrete example on the proposed change

- `len`: `ArrayProto` has 0 methods (`.proto []`, 33 `excludedKeys`); `RowTable` has ~6 rows (~1.8 KB).
- `mk`: `ArrayProto` has 0 methods; `RowTable` has ~8 rows (~2.5 KB).
- `push1` (`a.push(x)`): `ArrayProto` has only `push` in `push1`'s `EquationStore`, and `.proto []` in its `RowTable` (~8 rows).
- `mk`, `len`, `greet`, `push1`, and `array-iterable` (`[Symbol.iterator]`) all link via `StoreMaps` with 1-row `proto` handles and identical 33-key `builtins.keys`.

## What this duplicates

| Modeled concern | Existing owner | Relationship |
| --- | --- | --- |
| Prototype member demand | `KeyDemand` / `demandedSpecEntries` (`tools/array-prototype.mts`) | Reused directly for `ArrayProto`. |
| Built-in array invariant & excluded keys | `NormalGraph.builtins`, `arrayInvariant`, `StoreMaps.BuiltinsRel` | Extended with `GraphRow.proto` and `ProtoSound`; no parallel invariant. |
| Prototype field lookup (`readProto`, `ProtoHolds`) | `ProgramTyping.readProto`, `PositiveRules.viewOf` | Extended via `expandProto`; no parallel lookup rule. |
| Cross-unit interface linking | `RowTable`, `StoreMaps.matchStores`, `PassUnitSignatures` | Reused directly with `.proto []` on the wire. |
