# AGENTS_LOG

Record of design decisions, conversation, and checks for `con_leche_min.py`.
The checker itself does not read this file.

## Pedagogy

The checker is meant to be read and changed by someone with undergraduate
math and computer science, not a graduate logic course. That constraint
outranks compactness.

When a word from type theory is needed, the code or the example says what
it means in the same place, with a small example. The files in `examples/`
are the way in. Each one is a whole proof or a whole rejection.

The Python file is one script. It uses only the standard library. Comments
name the rule and point at a public reference. They do not stand in for a
machine-checked consistency proof.

## Words

`glossary.md` is a draft. It is not copied into the checker.

`Type n` is written that way. A type is what a term has, as in
`zero : Nat`. `infer` finds a type and `check` tests one. There is no
extra verb for that.

`# LEVEL` is 0, 1, or 2. The number in `Type N` is its universe level.
A pass is `elaborate`, `bind_names`, or the kernel. `--dump-layers`
writes one file per `# LEVEL`.

An inductive index comes after the colon. A `#N` is a de Bruijn index.
The value eliminated by `MATCH` or `REC` is the target, which is also
the keyword. A `METHOD` line is one constructor's case. A global name
is stored as `Const`.

The success line `proof checked`, the stage line
`level 1: resolved names to de Bruijn indices`, and the note
`while checking at level 0` stay as written. The level-2 stage line reads:
level 2: elaborated `LET` and `MATCH`.

## Spelling

Keywords are all caps: `FUN`, `FORALL`, `LET`, `IN`, `MATCH`, `RETURN`,
`WITH`, `END`, `REC`, `MOTIVE`, `METHOD`, `TARGET`, `INDUCTIVE`, `DEF`,
`THEOREM`, `WHERE`, `LEVEL`, `UNIVERSES`.

A type name has at least two characters: one leading capital and then
lowercase: `Prop`, `Type`, `Nat`, `Pa`, `Ty`. One capital letter is
rejected. `Prop` and `Type` are the only built-in types. `Type n` is
that one family. A type a file defines uses the same spelling.

Every other name is lowercase: constructors, definitions, theorems, and
locals (`zero`, `add`, `identity_prop`, `n`). One leading underscore is
allowed on an unused binder (`_k`). `_` alone is the anonymous binder.

The checker rejects a keyword in the wrong case, a capital on a name
whose type is not `Prop` or `Type n`, and a lowercase name on a type.
An inductive is a type even when its formation is a function (`Id`).
`# LEVEL` and `# UNIVERSES` are built-in keywords. The lines `level 0:`
and `while checking at level 0` stay as written.

Quoted checker output in the validation section below was produced
while keywords were still lowercase. Those quotes record that run.
The rules in this section are what the checker enforces now.

## What you run

```
python con_leche_min.py my_proof.txt
python con_leche_min.py my_proof.txt --dump-layers DIR
python con_leche_min.py --syntax
python con_leche_min.py --grammar
```

Success prints `proof checked`, one line for each pass that ran
(`level 2`, `level 1`, `level 0`), then `proved NAME : type` for each
`THEOREM`, then a count of the other declarations. Exit 0.

A rejected proof prints `{path}:{line}: {explanation}` on stdout, plus
indented notes. One note names the pass (`while elaborating level 2`,
`while resolving names at level 1`, or `while checking at level 0`).
Exit 1. Nothing is written to the dump directory.

Usage errors print the usage lines and exit 2. `--syntax` prints the
special words and symbols and exits 0. `--grammar` prints the syntax
as rules and exits 0. A picture of the same rules is harder to read,
so the flag prints the rules. `--help` prints the usage and exits 0.

`--syntax`, `--grammar`, `glossary.md`, and the behavior of the code
are four descriptions of one language. The agreement among them is
kept by hand. Nothing generates one from another. A change to a
keyword, a symbol, or a grammatical form has to be written in each
place that states it.

## Examples added later

`examples/10_underscore.txt` writes the binder `_` twice.
`examples/11_level1.txt` is a whole file at level 1.
`examples/12_paren_fun.txt` passes a parenthesized `FUN` as an argument.
`examples/13_id_sym.txt` eliminates `Id`. Every keyword and every
symbol in `SPECIALS` appears in at least one file under `examples/`.

## Conversation

The request was a Python proof checker one person can read and modify,
run as `python con_leche_min.py my_proof.txt`. It should accept proofs that
are analogs of proofs in a stronger system such as Lean, inside a fragment
known to be consistent, in the spirit of the Lean project con-leche. The
proof space does not have to be complete. If there are several levels, each
level is a complete copy of the proof, and a flag writes those copies to disk.

Design was settled before the script was written.

1. First sketch was a first-order natural-deduction checker for the set
   theory con-leche uses as its model. That was not chosen. The question
   back was whether the Calculus of Constructions or the Calculus of
   Inductive Constructions were options. Both are constructive, so both
   fit "choice: never". CoC (and the Extended Calculus of Constructions)
   cannot do large elimination: data such as natural numbers can be
   encoded, but you cannot compute a type by recursion on a number and
   then use that type. CIC is CoC plus strictly positive inductive types.
   Elaborating general CIC back into CoC is not sound, because large
   elimination has no translation. The choice was CIC-lite.
2. Choice: never. No axiom of choice, no excluded middle. Classical Lean
   proofs are out of scope.
3. Three levels. Level 2 is what a person writes. Level 0 is the only
   level the kernel trusts.
4. Input is ASCII only. An earlier note said UTF-8. That was changed
   before implementation. A UTF-8 BOM is rejected. CRLF is normalized.
   There are no character escapes.
5. Only Python libraries that ship with the interpreter.
6. Code and examples carry explanatory comments and links.
7. This file records decisions, progress, and changes.
8. Pedagogy is the top-level constraint, added after the fragment was chosen.

## The fragment

A small Calculus of Inductive Constructions.

Sorts: `Prop : Type 0`, and `Type n : Type (n+1)`. The header
`# UNIVERSES N` (N from 0 to 32) is the highest level the file may write.
The checker may still form `Type (n+1)` internally as the type of a
`Type n` the file was allowed to write.

A Pi type is a Prop when its codomain is a Prop, for any domain. That is
impredicativity, and it stops at Prop. If the codomain is `Type j` and the
domain is a Prop, the Pi is `Type j`. If both are Type, the Pi is
`Type (max i j)`. There is no cumulativity: `Type 0` is not `Type 1`.
Making Type impredicative is Girard's paradox, so it is rejected.

https://en.wikipedia.org/wiki/Calculus_of_constructions
https://en.wikipedia.org/wiki/Calculus_of_inductive_constructions
https://en.wikipedia.org/wiki/Girard%27s_paradox

Left out on purpose:

- axiom of choice and excluded middle
- propositional extensionality
- quotient types
- definitional proof irrelevance
- universe cumulativity and universe polymorphism
- user-declared axioms, `sorry`, and proof search
- mutual inductives and nested inductives

A `theorem` is a `def` that the success message names. It does not have to
live in Prop. `Id` is a Type-valued identity, so its proofs live in Type.
Lean's Prop-valued `Eq` needs proof irrelevance for the same computation,
and that rule is not here.

Definitions may not mention themselves. The only recursion is structural,
through `rec` or `match`. A budget of 1_000_000 reduction steps stops a
loop. The budget is a backstop, not part of the logic.

The declared type is what the kernel checks the elaborated term against.
Dumped files are legal inputs. Checking a dump does not look back at the
file it came from.

## Inductives

Parameters come before the colon, indices after. The final sort must be
the tokens `Prop` or `Type n`, not a name and not something that depends
on a parameter.

Strict positivity: the inductive may occur as a direct argument
(`Nat`, `Id Ty a a`) with its parameters passed unchanged. It may not occur
in the domain of an arrow (`(Bad -> Empty) -> Bad`) and it may not occur
inside another argument. A functional recursive argument (`Ty -> Ind`) is
rejected. The constructor must return the inductive applied to those same
parameters, then indices that do not contain the inductive.

https://coq.inria.fr/doc/master/refman/language/core/inductive.html

The inductive is added to the environment before its constructors are
checked, because `succ : Nat -> Nat` mentions `Nat`.

Prop elimination: an inductive in Prop that has at least one constructor
may be eliminated only into Prop. `Empty` (Prop, zero constructors) may be
eliminated into any sort. There is no singleton elimination. To carry data,
put the inductive in Type. That is why `Id` is in Type.

`rec Ind motive: M method ctor: t ... target: t end` takes methods in
constructor order. Iota reduction: a `rec` whose target is a constructor
becomes that constructor's method, applied to the constructor's arguments
and to one recursive result per recursive argument. `add n zero` computes
to `n`, so `refl Nat n` proves `Id Nat (add n zero) n`.

A motive is `FORALL indices, Ind params indices -> Sort`. The type of an
elimination is the motive applied to the actual indices and the target. It
is not the sort of the motive.

Level 2 `MATCH` has one target, a required `RETURN` motive, and branches
in constructor order: `| ctor args WITH ihs => body`. No nested patterns.
It elaborates to `REC`. Level 2 `LET (x : Ty) := v IN body` elaborates to
`(FUN (x : Ty) => body) v`.

## Passes

`# LEVEL` is 0, 1, or 2. `# LEVEL` and `# UNIVERSES` are both required,
in either order, before declarations. The header is where checking starts.
A level-2 file runs all three passes. A level-1 file runs `bind_names`
and then `Kernel`. A level-0 file runs only `Kernel`.

- `elaborate` (level 2 to level 1). `LET (x : Ty) := v IN body` becomes
  `(FUN (x : Ty) => body) v`. `MATCH` becomes `REC`, with one lambda per
  constructor argument and per recursive result. Building that `REC`
  asks `ElabAsk` which inductive the target has and what the branch
  argument types are. `ElabAsk` is a copy of `Kernel`'s methods, under
  its own name, so a reader can see what level 2 needs. It does not
  accept the proof. Positivity, conversion against the declared type,
  and "does this term have the type you wrote?" are not decided here.
  Two differences from `Kernel` on purpose: the copy calls
  `resolve_level2`, and it alone has `remember_def` / `force_def`, so a
  later match can ask about a definition level 0 has not checked yet.
- `bind_names` (level 1 to level 0). Local names become `#N`, through
  `resolve_level1`. An unknown name, a repeated name, or a leftover
  `LET` or `MATCH` is rejected here. A definition that mentions its own
  name is turned into a `Const` and left for `Kernel` to reject.
- `check_program` (level 0). Locals are `#N`. `sort_of_pi`, `lookup`,
  `conv`, reduction, and iota live on `Kernel`. `Let` and `Match` are an
  internal error if they arrive. Global names (`Nat`, `zero`, `add`)
  are still names; `resolve_level0` links those to a `Const`.

Only level 0 is trusted. A bug above it can make a good proof fail, or can
be caught because the final type would no longer match. It cannot add an
axiom. `Kernel` is the only acceptance check. `ElabAsk` is not a second
one. The two classes, and the three name walks `resolve_level0`,
`resolve_level1`, and `resolve_level2`, can drift. A comment on each says
to keep the copies in sync. `shift`, `subst`, `spine`, `contains_const`,
and `contains_bvar` stay one copy: they are `#N` arithmetic, and the
comment above them says both classes call them. `_push`, `_param_ctx`,
and `_Note` are shared context helpers, named as such, not copied.

`--dump-layers DIR` writes `{stem}.levelN.txt` and `{stem}.levelN.tree.txt`
for each pass's proof, from the input level down to 0, only after a
successful check. The `.txt` file is the next pass's input. The
`.tree.txt` file draws that same proof: one node per constructor, `App`
nested the way the parser built it, branches drawn with `|` and a
backtick. It is not a proof file. There is no separate flag. A failed
check does not write a partial tower. An earlier design note allowed
partial dumps. That was dropped.

The first implementation printed three views of one checked tree. Level 1
and level 0 differed only by a printer flag, so a proof with no `LET` and
no `MATCH` showed the same text twice, and there was no level-1 function
to run on its own. The passes above replaced that. Binder-name strings
may still sit on a level-0 term in memory so an error can say `n` and the
success line can say `FORALL (Pa : Prop), Pa -> Pa`. The level-0 file does
not print those strings. A reparsed level-0 file stores the binders as `_`.

`shift` and `subst` on `#N` follow Loeh, McBride, and Swierstra. A de
Bruijn index is a `#N`. The context stores the nearest binder at `#0`.
The stored type is valid
outside that binder. Lookup shifts it by `i + 1`.

https://en.wikipedia.org/wiki/De_Bruijn_index
https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf

Worked reading, checked by rechecking the level-0 dumps:

- `FORALL (Pa : Prop), Pa -> Pa` prints as `FORALL (Prop), #0 -> #1`. The
  arrow binds a proof that is not mentioned, so the proposition moves from
  `#0` to `#1`.
- `FORALL (Pa : Prop), Empty -> Pa` prints as `FORALL (Prop), Empty -> #1`.
- `FORALL (Pa : Prop), FORALL (Qa : Prop), And Pa Qa -> And Qa Pa` prints as
  `FORALL (Prop), FORALL (Prop), And #1 #0 -> And #1 #2`.

Reusing a real name is an error, so a level-1 dump with names resolves
the same way again. `_` may be repeated and cannot be mentioned.

The printer uses `->` only when the bound variable is unused. A raw
`Pa -> Pa` still has names, and its binder is `_`, so it stays an arrow.
A resolved term, including level 0, is an arrow only when `#0` is not free.
Level-0 binders are stored as `_` even when the body mentions them, so the
name alone is the wrong test. Using it printed the identity as
`Prop -> #0 -> #1`. The fix prints `FORALL (Prop), #0 -> #1`.

## Consistency story, and what this file is not

con-leche checks Lean proofs in a model of ZF without infinity and without
choice, plus an omega-chain of Grothendieck universes in Tarski form.
Infinity is derivable there. Choice lives in con-leche's meta-logic and is
not used by this checker. Dropping the "equinumerous with the universe, or
a member" clause from `IsTGUniverse` is inconsistent. con-leche accepts
only `propext`, `Classical.choice`, and `Quot.sound` as axioms. This
fragment takes none of those three.

https://github.com/leanprover/con-leche
https://leanprover.github.io/con-leche/con-leche-proof-idea.html
https://leanprover.github.io/theorem_proving_in_lean4/Axioms-and-Computation/

This script does not contain that set-theoretic proof. It implements a
fragment that model interprets. A file states a finite ceiling with
`# UNIVERSES N`.

## Surface syntax worth not re-breaking

`FUN`, `FORALL`, `LET`, `MATCH`, and `REC` extend as far right as they can.
They are not atoms: parentheses are required when one is passed as an
argument. `->` is right-associative and weaker than juxtaposition.
Application stops at a keyword. Comments are `--`. Dots in names are an
error; write `REC Nat ... END`. Reserved words include `MOTIVE`, `METHOD`,
`TARGET`, `END`, `WITH`, and `IN`. `Type` and `Prop` are reserved too,
with one leading capital. See Spelling.

Level 1 and 2 reject `#N`. Level 0 rejects named binders.

Motive errors are reported on the motive term, not on the `rec` or `match`
keyword. Constructor errors are reported on the constructor line.

Iota lives in `Kernel._whnf_rec`. An earlier split left a stub on the class
and a real function assigned over it. That override was removed. Do not
put it back.

## Changes during implementation

- Constructors such as `succ : Nat -> Nat` failed until the inductive was
  inserted into the environment before the constructor types were checked.
- A match arity message used Python `and` instead of addition. The count
  is now `len(domains) - n_rec`.
- The level-0 identity was first written `forall (Prop), #0 -> #0`. That
  term is the wrong reading: the inner codomain would be the proof bound
  by the arrow. The file is `#0 -> #1`, and that is what checks.
- The source file contained "Loeh" spelled with an o-umlaut (UTF-8 bytes
  `c3 b6` at offset 8123). Proof files were already ASCII. The citation is now "Loeh",
  matching https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf . The checker
  source and the examples decode as ASCII.
- Comments at the top, at weak-head reduction, and at conversion say what
  those words mean for an undergraduate reader.
- The three levels were then split into `elaborate`, `bind_names`, and
  `check_program`. See "Passes" above. `Kernel.infer` no longer expands
  `let` or `match`. Match elaboration asks `method_type` for branch
  domains and writes those domains back as names, so the level-1 file
  contains no `#N`.
- Shared typing code was then copied instead of called across passes.
  `ElabAsk` is the level-2 copy of `Kernel`. The name walk is
  `resolve_level2`, `resolve_level1`, and `resolve_level0`. The request
  was two copies with different names, even if they drift, with a
  comment that they need to be kept in sync. `#N` arithmetic stayed
  shared, and the function comment says who calls it.

## Validation on 2026-12-23

The quotes in this section use the keyword spelling from that run
(`fun`, `forall`, `let`, `match`, `rec`) and the one-letter type names
`P`, `Q`, and `A`. Keywords are all caps now, and a type name has at
least two characters. See Spelling. The accept and reject results are
what that run checked.

Command shape: `python3 con_leche_min.py FILE [--dump-layers DIR]`, then
the same command on each dumped file. `python3 -m py_compile con_leche_min.py`
succeeded. The checker, every file in `examples/`, and the dumped files
decode as ASCII.

Successes, including a recheck of every dumped level:

- `examples/01_identity.txt`. `proved identity_prop : forall (P : Prop), P -> P`
  and `checked 1 other declaration(s)`. Level 0 prints
  `forall (Prop), #0 -> #1`.
- `examples/02_nat_add_zero.txt`. `proved add_zero_right : forall (n : Nat), Id Nat (add n zero) n`.
  Level 2 still contains `match`. Level 1 contains `rec Nat` and no `match`.
  Level 0 contains `#0` and prints
  `forall (Nat), Id Nat (add #0 zero) #0`.
- `examples/03_empty.txt`. Both `ex_falso_prop` and `ex_falso_nat` are proved.
  Level 0 prints `forall (Prop), Empty -> #1`.
- `examples/04_and_swap.txt`. Levels 1 and 0 recheck. Level 0 prints
  `forall (Prop), forall (Prop), And #1 #0 -> And #1 #2`.
- `examples/08_level0_identity.txt`, written by hand at level 0.
  `proved identity_prop : forall (Prop), #0 -> #1`. The dump directory
  contains only the level-0 file, and that file rechecks.
- `examples/09_let.txt`. Level 2 contains `let (`. Levels 1 and 0 do not.
  Level 1 contains `fun (q : P)`. Both recheck. Level 0 prints
  `forall (Prop), #0 -> #1`.

Expected failures, stdout, exit 1, stderr empty where it was checked
(examples 01 and 05):

- `examples/05_fail_apply.txt:12:` `zero zero` applied, but the type is `Nat`.
  With `--dump-layers` pointed at a directory that already held a marker
  file, the directory was unchanged.
- `examples/06_fail_prop_elim.txt:18:` the motive `fun (_w : And P Q) => Nat`.
  The message says a match may only produce a Prop.
- `examples/07_fail_positive.txt:13:` `| wrap : (Bad -> Empty) -> Bad`
  is not strictly positive. Line 13 is the constructor. An earlier run
  expected line 12, from before a comment line was added. The kernel was
  left pointing at the constructor.

Input rejection: a file with byte `c3` prints `not ASCII` and exits 1.
A file with a UTF-8 BOM prints `BOM` and exits 1. No arguments exits 2
and prints `usage:`.

The same commands were run again after `elaborate`, `bind_names`, and
`check_program` became separate passes. The results above still hold.
They were run once more after `ElabAsk` and the three `resolve_levelN`
copies landed. The results above still hold, including the level-1 text
of `let_id` and of `add`, the stage lines, and the level-0 notes on
failures 05, 06, and 07.

A level-2 success also prints the three `level N:` lines. Checking the
level-1 dump of `09_let` prints the level-1 and level-0 lines and does
not print the level-2 line. Checking `08` prints only the level-0 line.
Failures 05, 06, and 07 carry the note `while checking at level 0`.
The level-1 text of `let_id` is `(fun (q : P) => q) p`. The level-1 text
of `add` is a `rec Nat` whose `succ` method is
`fun (k : Nat) => fun (ih : (fun (_k : Nat) => Nat) k) => succ ih`.

After the tree dump was added, examples 01, 02, 03, 04, 08, and 09 still
check, and 05, 06, and 07 still fail as above. `--dump-layers` on 01
writes six files. On 08 it writes only the level-0 pair. On 05 it writes
nothing. The level-2 tree of `let_id` has a `Let` node. The level-1 tree
has `App` whose `fn` is `Lam`. `Id Nat (add n zero) n` is a nest of
`App` nodes, not one flat spine. A `.tree.txt` file is rejected if
checked as a proof. The `.txt` dumps still check.

After the glossary phrases were applied to the checker, the same
examples were run again. 01, 02, 03, 04, 08, and 09 still check, with
the same stage lines and the same `proof checked` line. 05 still fails
at line 12, 06 at line 18, and 07 at line 13, each with
`while checking at level 0`. 08 still prints
`forall (Prop), #0 -> #1`. The level-0 dump of 02 still prints
`forall (Nat), Id Nat (add #0 zero) #0`. The level-1 `succ` method is
still `fun (k : Nat) => fun (ih : (fun (_k : Nat) => Nat) k) => succ ih`.
A level-2 tree of a `match` labels the eliminated value `target`.
`--dump-layers` on 01 writes six files, on 08 only the level-0 pair,
and on 05 nothing. A `.tree.txt` file is still rejected. The checker,
the glossary, the log, and the examples are ASCII.
