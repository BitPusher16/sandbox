# AGENTS_LOG

Record of design decisions and progress for `con_leche_stretch`.
The checkers do not read this file. A student starts at `start.txt`.

## Goal

A person who knows undergraduate computer science (recursion, trees,
parsers, lexers) and has written declarative programs, but not functional
ones, should be able to read this directory in order and see how a proof
checker works. The existing checker in `../con_leche_min` stays as it is.
This directory does not import it.

## Decisions

The lesson is a sequence of runnable checkers, not one larger copy of
`con_leche_min.py`.

- Chapter 1 checks dependent functions only. The identity proof is the
  whole example. Input uses names. The checker turns local names into de
  Bruijn indices (`#N`) and says so in the trace.
- Chapter 2 adds `Nat` and equality on `Nat` (`Idnat`). The recursor types
  are written out in the Python, as formulas, not computed by a loop.
  `add n zero` is `reflnat` because the recursor computes. `add zero n`
  is an explicit induction.
- Chapter 3 adds `Empty` and `And`, still handwritten. `Empty` may produce
  a `Nat`. `And` may produce only a `Prop`.
- Chapter 4 lets a file declare an inductive. `method_type` is a loop
  whose steps are named. A self-test checks that the loop reproduces the
  handwritten `Nat` and `Id` types.
- Chapter 5 adds `LET` and `MATCH`. `LET` is `(FUN (x : Ty) => body) value`.
  `MATCH` asks the chapter 4 checker for each method type and builds those
  functions. There is no second kernel.

Spelling is enforced by the checker. A keyword is all capitals and at
least two letters. `Prop` and `Type` have one leading capital. A name
whose type is `Prop` or `Type n` is written the same way (`Pa`, `Nat`,
`Empty`, `Id`, `Ty`, `Idnat`). An inductive uses that spelling even when
its formation is a function, because the sort after the parameters is
`Prop` or `Type n`. A proof, a value, or a definition whose type is not
a sort is lowercase (`p`, `zero`, `reflnat`, `identity`). One capital
letter is rejected. `check_written_name` rejects a bad shape at parse
time. `require_role` rejects a legal shape used for the wrong sort,
after the type is known.

Rejected for this directory, on purpose:

- A second copy of the typechecker (`ElabAsk` in the old checker).
- Dumping each pass as another legal file, and the name-restore pass
  that existed to make that possible.
- `--grammar` and the tree printer.
- Normalization by evaluation, metavariables, and implicit arguments.
- Python in a functional style. The code is records, procedures, and
  recursion over trees. No `lambda`, no `map`/`filter` as the way a rule
  is written.

A declaration ends with `.`. Keywords are the same words as in
`../con_leche_min`, in capitals. `start.txt` says how a name is spelled.

Universes are predicative for `Type` and impredicative for `Prop`, with
no cumulativity, same as the old checker. The ceiling is level 16, only
so a typo fails clearly.

Trace: every failure prints the rule trace. A success prints it with
`--trace`. The trace is the textbook. Comments do not restate a rule
that the trace already shows.

Chapter 5 elaborates a definition, then `bind` walks the result.
`LET` is not a term. The parser builds `(FUN (x : Ty) => body) value`.
`MATCH` becomes `REC` during elaboration, and the branches are bound
there. `bind` returns a tree unchanged when `has_unbound_name` is false,
so a second walk leaves those indexes alone. Binder names stay on the
nodes, which is what the trace prints. Inside `add`, after both
parameters, the nearest local is `m` (`#0`) and `n` is `#1`. The zero
branch is that `#1`.

The chapter 4 self-test compares `method_type` with two handwritten
formulas. `Nat.succ` uses `nat_succ_method_type` from chapter 2.
`Id.refl` uses the same shape as `idnat_refl_method_type`, written
`refl Nat a`, because the declared equality takes the type as a
parameter.

Run commands from this directory with `python3`.

## Files

- `start.txt` — where a student starts.
- `learn/terms.py` — term records, `shift`, `subst`.
- `learn/core.py` — chapter 1, parser, and the driver the later chapters use.
- `learn/nat.py` — chapter 2. Importing `learn/logic.py` registers `Empty`
  and `And` in `nat.REC_RULES`. Chapters 4 and 5 use their own `rule_rec`.
- `learn/logic.py` — chapter 3.
- `learn/inductive.py` — chapter 4, including `method_type`.
- `learn/sugar.py` — chapter 5.
- `learn/testall.py` — the five self-tests, in chapter order.
- `examples/01` through `examples/05` — one file per fact or failure.

## Progress

- 2026-12-24: Directory created empty. Plan recorded above.
- 2026-12-24: Chapters 1–5 are implemented. `python3 -m learn.testall`
  prints `all chapters: self-test ok`. That run covers identity, both
  addition facts, `Empty` producing a `Nat`, swapping `And`, the
  positivity failure, the `Prop` restriction, both method-type
  comparisons, `LET`, and `MATCH`.
- 2026-12-24: Spelling is enforced. Keywords are all capitals. A name
  whose type is `Prop` or `Type n` has one leading capital. Other names
  are lowercase. A capitalization error during parsing is reported as
  `file:line: message`. `python3 -m learn.testall` prints
  `all chapters: self-test ok`.
