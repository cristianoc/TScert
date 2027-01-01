# Draft: library contracts audited by TScert's users

The properties expected of a design that lets a user of TScert state, audit
and use contracts for the libraries their program calls. The draft states
what the design must achieve; how it does so belongs to a design that
answers it.

**Goal.** A user has the toolkit TScert's developers have for establishing
trust in outside code, and is guided through the process they should follow.
TScert's developers can do their own library audits by the same route.

## The existing mechanism this extends

[Declarative foreign contracts](../SOURCE-CONTRACTS.md#declarative-foreign-contracts):
audited `.d.ts` files that state a library's signatures, effects, bounds and
trust tags. [Modeling a library](../SOURCE-CONTRACTS.md#modeling-a-library)
says what an audit covers. The mechanism serves TScert's developers:

| Step of an audit | TScert's developers | TScert's users |
| --- | --- | --- |
| State an ordinary type | a contract file | a package's `.d.ts`, or a `declare` |
| State a stronger promise (a limited effect, a postcondition) | a contract file | none |
| Load contracts, checking they are well formed | fixed files of `tools/contracts/` | none |
| Scaffold a contract and pin what it was audited against | `@reviewed` texts; `dev/host-audit.mts` for a host family | none: the tool is outside the npm package |
| Test a contract under Node | TScert's suites, such as `tests/native-contracts.mts` | no harness supplied |
| Follow a documented process | sections across the internal documents | advice to keep host boundaries small and audited ([AGENT-GUIDE.md](../AGENT-GUIDE.md)) |
| List the contracts a verdict relies on | `--contracts` | `--contracts` |

## The example

`total` is outside code that reads its array and changes nothing:

```ts
declare function total(xs: number[]): number;

export function f(xs: number[]): number {
  if (xs.length === 0) return 0;
  total(xs);
  return xs[0];
}
```

`f` is refused at `xs[0]`: an ordinary type lets `total` empty the array.
Declaring the result `Effects<{}, number>` is refused as well, since it
"states an effect of code no run checks". The user has read `total` and knows
the promise holds, and has nowhere to say so.

Under the design, the user states the promise in a contract of their own
project, follows the audit process, and adopts the contract. `f` is then
expected to verify, and the report names the contract on `total` as the
user's.

## Expected properties

### For the user

1. **Complete toolkit.** From the installed npm package, a user can perform
   every step of the table above: state, check, scaffold, pin, test and list.
2. **Guided process.** One guide, written for a reader who knows TypeScript
   and not TScert's internals, takes the user through an audit: what to read
   in the library, the questions to answer (callbacks, aliases, coercions,
   retained arguments, normal and exceptional exits), what evidence to
   collect, and when to audit again.
3. **The user vouches.** The audit is the user's responsibility. TScert
   states what it checked mechanically and that the rest is assumed. It
   does not claim to confirm that the process was followed or that the
   tests suffice.
4. **Useful diagnostics.** A malformed contract, or one that no longer
   matches the declaration it was audited against, is refused with its
   location and what to do about it.

### For trust

5. **Explicit adoption.** A user's contract takes effect because the user's
   project adopts it. Installing a dependency that ships contracts adopts
   none of them.
6. **Attribution.** The report of what a verdict relies on says, for each
   contract, whether TScert or the user's project supplies it.
7. **The same meaning of `verified`.** A user's contract is an assumption of
   the kind TScert's library contracts are, and the theorem is relative to
   it in the same way
   ([what "verified" means](../DESIGN.md#what-verified-means)). A false
   contract can make a verdict false of the running program.
8. **Callers are checked.** Every precondition a contract states is
   established at each call. A clause TScert cannot represent is refused,
   never dropped.

### For TScert's developers

9. **One route.** A library contract has one language, one loader and one
   set of checks, whoever writes it. TScert's library contracts use that
   route.
10. **Movable contracts.** Moving one of TScert's library contracts to a
    user's project leaves every verdict that relies on it unchanged; only its
    attribution differs. This is the test that the two toolkits are equal.

## Scope

The properties concern contracts for libraries and host code. Contracts that
define how the language itself is modeled stay with the verifier: the
[built-in exceptions](../../tools/contracts/README.md#built-in-exceptions),
and entries whose `@lowering` tag changes how a program is translated.

## Relation to PR 527

[PR 527](https://github.com/cristianoc/TScert/pull/527) makes callers
establish an ambient or `.d.ts` declaration's `@requires`, and refuses
stronger promises written directly on such declarations. Both agree with
properties 7 and 8, and it can proceed without waiting for this design. It
names `tools/contracts/` as the place for a stronger promise about outside
code; this design gives users a place of their own.

## Questions for the design

- **What an ambient declaration is pinned to.** A package has a version and
  a declaration text. The code behind a `declare function` may have neither.
- **Overlap.** Whether a user's contract may replace or strengthen one that
  TScert supplies for the same operation, and how the report shows it.
- **Sharing.** How a contract audited in one project is reused in another,
  given explicit adoption.
- **Evidence in the report.** Whether the report shows what evidence a
  contract records, such as its pin and its tests, and how it avoids
  presenting that as confirmation.
