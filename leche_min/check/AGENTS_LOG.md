# check/ — status for a later session

Tiny proof checker. Proofs and data are one language. A proof is correct when
it has the goal as its type. The checker rewrites the proof inside out until
the line is `<the goal>`.

Run from this directory:

    python3 check.py examples/logic.txt           # every step
    python3 check.py examples/logic.txt --quiet   # verdict only

`python` is not available. Use `python3`. Success prints `OK: N theorem(s) proved: ...` and exits 0. Failure prints `ERROR line ..., column ...` and exits 1.

Do not edit `con_leche_min`, `con_leche_stretch`, or `con_leche_rewrite_only` while working here. Those are a different checker.

## Files

- `check.py` — infer, check, compute, match, declarations. The kernel.
- `syntax.py` — trees, parser, printer, `free_names`, `substitute`. No truth decisions.
- `examples/nat.txt`, `logic.txt`, `bool.txt` — must keep succeeding, verbose output included.
- `examples/bad/` — `false_statement.txt`, `wrong_direction.txt`, `circular.txt`, `bad_name.txt`. Each must keep failing.
- `tutorial/tutorial.txt` — must keep succeeding (13 theorems).
- `README.md` mentions `python3 test_check.py`. That file does not exist.
- Printing goes through `syntax.text` / `syntax.show`. Names the user wrote. Never raw indices.

## Output contract

Keep this shape. A fix that is right but prints indices, or drops the before/after marks, is a regression.

- `step N, RULE <name>`
- `here:  <old>  becomes  <new>`
- `GOAL` or `PROOF`, then `before` with `---` under the consumed span, `after` with `^^^` under the produced span
- `<statement>` means a proof of that statement was checked
- A normal form has no extra marks
- Keywords ALL CAPS. Types Capitalised, two or more letters (`[A-Z][a-z][a-z0-9_]*`). Data and proofs lowercase. Users cannot type the prime `'`.

Verbose output of `examples/nat.txt`, `logic.txt`, and `bool.txt` was diffed after the fix below and matched the previous run byte for byte.

## Design that is settled

- Surface syntax stays named. `same` compares two terms by renaming each binder to `#<depth>` and comparing the printed text. That is alpha-equality for the `Fun` / `Arrow` / `App` / `Eq` / `Var` fragment, not a license to print `#N` to the user.
- `substitute` (syntax.py) is simultaneous and renames a binder to `name'` when the incoming value would capture it. The inner call renames again if that prime is already a binder.
- Term binders go through `bind`. A `FUN`, a parameter, a `MATCH` field, or a `WITH` name cannot reuse a name that is in scope, in `also`, or in `self.types`. `_` is the hidden name of a non-dependent `A -> B` and is exempt. The parser rejects `_` as a user name.
- An `Arrow` written in a type does **not** call `bind`. `(one : Nat) -> ...` is allowed even when `DEF one` exists. The bound `one` is a different variable from the global. This is the case the bug abused.
- `MATCH` in a `DEF` must be the whole body, with one scrutinee parameter, and no other parameter may mention that parameter. Nested `MATCH` in a case is rejected. Theorems are never unfolded. Constructors are not defs.
- Compute reduces under binders before beta (`children` first, domain before body). Induction and `compute-match` are separate from that walk: `Match` cases are not `children`, so a generic walk does not enter them.
- There is no Nat prelude. Examples declare their own `Nat`.

## The bug (fixed)

Reduction treated every name in `self.defs` as the global, including a name bound by an enclosing `Fun` or `Arrow`.

```
TYPE Nat = zero | succ(Nat)
DEF one : Nat := succ(zero) END
THEOREM bad : (one : Nat) -> one = succ(zero)
PROOF FUN (n : Nat) => REFL END
```

`bad` says "every natural equals succ(zero)". It was accepted. Compute rewrote the goal to `Nat -> succ(zero) = succ(zero)` by unfolding the bound `one`, then `REFL` succeeded. Exit 0.

The same file continued with:

```
THEOREM false_fact : zero = succ(zero)
PROOF bad(zero) END
```

That second theorem was **not** accepted, even before the fix. Inferring `bad` computes its type first, so the same unfold erased the dependency and `bad(zero)` had type `succ(zero) = succ(zero)`, not `zero = succ(zero)`. The false statement that actually exited 0 is `bad` itself.

Why a long search missed it: shadowing `zero`, `succ`, or a parameter does not unfold, because those names are not in `self.defs`. The collision appears only when the binder reuses a **defined** name. `substitute` and `same` were checked against capture and alpha examples and were not this hole. Do not start another de Bruijn rewrite of the printer.

## The fix

`Checker.compute_once` takes `bound`, the names of enclosing binders. The domain is walked with the outer `bound`. The body (or arrow result) is walked with `bound + (binder,)`. A variable in `bound` is not unfolded, even if `self.defs` has that name.

After the fix the file above fails at `bad`:

    step 1, RULE refl: anything equals itself
    here:  REFL  becomes  <n = n>
    wanted  n = succ(zero)
    got     n = n

`false_fact` is not reached. A goal that mentions the global under a **different** binder still unfolds: `(k : Nat) -> one = succ(zero)` is proved by `REFL`. `n = one` still fails, and the error shows the unfolded goal `n = succ(zero)`.

Checked after the fix: `nat.txt`, `logic.txt`, `bool.txt` verbose diffs empty; those three plus `tutorial/tutorial.txt` exit 0; every `examples/bad/` file exits 1, including `shadowed_one.txt`.

## Not this bug (do not re-litigate without a new program that exits 0)

- Prime renaming in `substitute` blocked the classic `(FUN x => FUN y => x)(y)` capture on the cases that were traced. Term `FUN` cannot shadow an in-scope name, so that redex often fails at `bind` before reduction.
- `same` agreed with a separate de Bruijn alpha check on the small `Fun`/`Arrow`/`App`/`Eq` fragment that was fuzzed. It is absolute depth levels plus printed text, not relative indices.
- A `MATCH` that tries to prove `n = succ(zero)` or `n = zero` fails on the `zero` case (`zero = succ(zero)` or the successor case wanting `succ(k) = zero` and getting `k = zero`). `CONG(succ, ih)` does not skip the zero case.
- `examples/nat.txt` and closed `add`/`Bool` equations that were tried did not collapse a variable to `succ(zero)`.
- `free_names` and `substitute` do not walk `Match`. That is unreachable for well-parsed goals and arguments: `MATCH` is only a whole body, a whole case, or the body of a `FUN` parsed with `body()`, and a `DEF` rejects `MATCH` under `FUN`.

## Residual

- `examples/bad/shadowed_one.txt` is that program and must exit 1. Re-run it after any change to compute, substitute, or arrows. It must not grow a second theorem such as `bad(zero)`: that line already failed before the fix, so the file would no longer tell the two checkers apart.
- Arrow binders still skip `bind`, so a type may reuse a global name. Compute must keep treating that occurrence as the binder. Recording the name in `self.locals` is a separate policy choice and was not required for the fix.
- No consistency proof. README says it has not been compared against Lean.
