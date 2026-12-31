// Generic interfaces with conditional object-intersection members (`Branded`,
// `DepSafeOf`), transitive computed-member interfaces/heritage/aliases, and
// `conditional 'infer'` / bare `extends` over computed-member declarations.
type Branded<T> = T extends object ? T & { readonly tag: true } : T;

class Managed {
  readonly managed: true = true;
}

type DepSafeOf<T> = T extends object ? T & Managed : T;

// Repro 1: generic interface referencing another generic interface with a
// conditional member, plus heritage extension and a generic wrapper alias.
interface Values<T> {
  get(): Branded<T>;
}
interface Mapper<V> {
  map(values: Values<V>): number;
}
interface SubValues<V> extends Values<V> {
  extra(): number;
}
type ValuePair<V> = { readonly values: Values<V> };

export function useMapper(
  m: Mapper<{ x: number }>,
  v: Values<{ x: number }>,
): number {
  return m.map(v) + v.get().x;
}

export function useMapperIndirect(m: Mapper<{ x: number }>): number {
  return m.map({ get: () => ({ x: 1, tag: true }) });
}

export function useSubValues(
  s: SubValues<{ x: number }>,
  p: ValuePair<number>,
): number {
  const obj = s.get();
  return obj.x + (obj.tag ? 1 : 0) + s.extra() + p.values.get();
}

// Repro 2: closed instantiation computing an object intersection + `infer`.
interface AbstractBox {
  readonly kind: "box";
}
interface Box<V> extends AbstractBox {
  get(): Branded<V>;
}
type Unbox<B extends AbstractBox> = B extends Box<infer V> ? V : never;

export function id(x: Unbox<Box<{ a: number }>>): { a: number } {
  return x;
}

export function readDepSafe(
  obj: DepSafeOf<{ a: number }>,
  prim: DepSafeOf<string>,
  mixed: DepSafeOf<string | { a: number }>,
): number {
  const fromMixed =
    typeof mixed === "string"
      ? mixed.length
      : mixed.a + (mixed.managed ? 1 : 0);
  return obj.a + (obj.managed ? 1 : 0) + prim.length + fromMixed;
}

// Repro 3: `conditional 'infer'` and bare `extends` over a computed-member
// generic interface (both directly and through a derived interface).
interface AbstractEagerCollection {
  readonly kind: "eager";
}
interface EagerCollection<K, V> extends AbstractEagerCollection {
  get(key: K): DepSafeOf<V>;
}
interface SubEagerCollection<K, V> extends EagerCollection<K, V> {
  size(): number;
}
type KeepEager<Defs> = {
  readonly [K in keyof Defs]: Defs[K] extends AbstractEagerCollection
    ? Defs[K]
    : never;
};
type ExtractKV<Defs> = {
  readonly [K in keyof Defs]: Defs[K] extends EagerCollection<
    infer K2,
    infer V2
  >
    ? { readonly k: K2; readonly v: V2 }
    : never;
};
interface MyInputs {
  readonly nums: EagerCollection<string, number>;
  readonly objs: SubEagerCollection<string, { readonly n: number }>;
}

export function useCascade(
  kept: KeepEager<MyInputs>,
  extracted: ExtractKV<MyInputs>,
): number {
  const obj = kept.objs.get("k");
  return (
    kept.nums.get("a") +
    obj.n +
    (obj.managed ? 1 : 0) +
    kept.objs.size() +
    extracted.nums.v +
    extracted.objs.v.n
  );
}
