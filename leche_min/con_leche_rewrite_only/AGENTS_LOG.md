# con_leche_rewrite_only

One checker, `rewrite.py`. It accepts a proof when the normal form of the
stated type and the normal form of the type of the body are the same string.

```
python3 rewrite.py FILE [--trace]
python3 rewrite.py --self-test
```

Run it from any directory. On 2026-12-25, `--self-test` printed
`rewrite checker: self-test ok`. That run covers every example file in
`con_leche_stretch/examples` and `con_leche_min/examples`, the spelling
gate those checkers enforce, and the eta contraction rule.

`con_leche_min` and `con_leche_stretch` were left unchanged.

## What meets as one string

The body of a proof is a program. The statement is a type. `FUN (p : Pa) => p`
and `FORALL (Pa : Prop), Pa -> Pa` have no common reduct. The check that
does meet is:

```
canonical(norm(type of the body)) == canonical(norm(statement))
```

Three files show the three situations.

Identity. Both strings are `(FORALL Prop (FORALL #0 #1))`. The body is a
function. Its type is the statement. Nothing in the statement has to
compute.

`add n zero`. `add` recurs on its second argument, so the statement
computes. Both strings are `(FORALL Nat ((Idnat #0) #0))`, which is
`Idnat n n`. The proof body is `refl`, and the type of that `refl` is the
computed equation.

`add zero n`. The statement does not compute to `Idnat n n`. Induction
still proves it. Both strings stay stuck on the same recursor:

```
(FORALL Nat ((Idnat (REC Nat (FUN Nat Nat) [zero zero] [succ (FUN Nat succ)] #0)) #0))
```

The `[zero zero]` method is the constant `zero`, because the zero case of
`add zero n` returns the first argument. The successor method has
contracted by eta to `FUN (k : Nat) => succ`. The target `#0` is the
variable `n`, so iota does not fire. The proof's synthesized type contains
that same stuck term.

A definition is installed only after this comparison. The body cannot
unfold its own name while it is being checked.

## Reading the steps

Every file run prints the script before `proof checked`. A line is
printed again only when its text changes, and the indented line under it
says why.

The first block is the declaration text. `THEOREM` or `DEF` is dropped,
then the name and the colon after it, then a final period. `:=` splits
what remains into the definition type and the body. Layout (line breaks
and indentation) is dropped when it changes the text.

The definition type and the body are then each taken from that text to
indexes and to the parenthesized canonical line. An arrow is written out
as an unnamed `FORALL`. Each use of a local name becomes `#N` on its
own line. `#0` is the nearest binder. Binder words are then dropped. `LET x : T := v IN b` is the
application `(FUN (x : T) => b) v`. `END` only closes a match or a
recursor, so it is dropped. `RETURN motive WITH` is the same match as
`MOTIVE:`. `MATCH` is then `REC`: each branch is wrapped in `FUN`,
constructor arguments first and then one input for each recursive
argument.

The type of the body starts from the body, before that body is
normalized. Each typing rule that changes the line is printed. A variable
is replaced by the type stored on its binder, shifted. A `FUN` becomes
the `FORALL` of its domain and the type of its body. An application
becomes the result side of the function's type, with the argument
substituted. Normalization of that computed type follows.

« » wraps the text changed by the sentence under that line. On a typing
step or a computation step it wraps the whole subterm that rule rewrites.
The last line of a definition type, a body, and a type of the body says
`normal form` and has no marks. The checker compares the normal form of
the definition type with the normal form of the type of the body.

The lines after the script are `show` of each stated type, with the names
from the file kept. Exit 0 means every declaration passed. A failure
prints the script that was produced, then `path:line: message`, and exits
1. `--trace` adds the head steps taken while a type was being built.
Those notes stop after 400 lines. The prelude that installs `Nat` or
`And` does not print a script. The file's own definitions do.

`python3 rewrite.py --self-test` stays a one-line summary. It checks that
an `add n zero` script contains `delta add`, a marked redex, and `normal
form`, and that identity's script drops `THEOREM` and `identity` and
shows the `FUN` typing rule.

## Why the string is unique

The terms are trees. Substitution under a binder is `shift` and `subst`
on those trees. A local string replace cannot do that job without an
explicit-substitution calculus, so the rewrite loop runs on trees. The
observable is the printer.

`canonical` erases binder names, prints variables as `#N`, and
parenthesizes every application and every binder. Two trees that differ
only by the words on binders print as one string. `#0` is the nearest
binder.

The loop is deterministic:

- `norm` rewrites the children, then the head, and repeats when the head
  was a redex.
- `whnf` rewrites only the head. Typing uses it when it needs to see a
  sort, a function type, or a constructor. A lambda is already a head
  value there, so `whnf` does not eta-contract.
- Eta in `norm` only contracts. `FUN x => f x` becomes `f` when `x` is
  not free in `f`. Expanding a term to eta-long form does not terminate,
  so the machine never does it.
- Defined names unfold. Inductive names and constructors stay.
- Fuel is 500_000 steps, shared by typing and normalization. It is the
  guard against a definition that expands without end. These examples do
  not spend it. `equals` does not put the fuel back the way stretch's
  `try_conv` does.

This fragment is predicative `Type`, impredicative `Prop`, no
cumulativity, strict positivity, and structural recursion only. That
fragment is strongly normalizing, and a fixed strategy then yields one
string. This file does not contain a proof of that theorem. The fuel
counter is not that proof either.

## Phase 0. Spelling, before any rewrite

A gate on words. It does not change a term.

Keywords are all caps and at least two letters: `FUN`, `FORALL`, `DEF`,
`THEOREM`, `REC`, `MOTIVE`, `METHOD`, `TARGET`, `END`, `LET`, `IN`,
`MATCH`, `RETURN`, `WITH`, `INDUCTIVE`, `WHERE`. Wrong case reports the
keyword, as in `` `fun` is the keyword `FUN`. ``

`Prop` and `Type` have one leading capital. They may be arguments. They
are reserved, so they cannot be variable names. `` the built-in type is
`Prop`, with one leading capital. ``

A name whose type is a sort (`Prop` or `Type n`) has at least two
characters, one leading capital, then lowercase, digits, or underscore:
`Pa`, `Nat`, `Id`, `Empty`, `And`, `Bool`. One capital letter is rejected.
An internal capital is rejected (`IdNat`).

Any other name is lowercase: proofs, values, constructors, and a
definition whose declared type is a function even when that function
returns a sort (`identity`, `add`, `zero`, `refl`, `identity_type :
Type 0 -> Type 0`).

`_` is an anonymous binder and may repeat. `_k` is an ordinary lowercase
name. It is rejected where a type name is required.

The shape is checked when the word is read. The role is checked again
once the type is known. An inductive uses the type-name shape because
the sort at the end of its formation is `Prop` or `Type n`, including
when parameters make the formation a function. The role message shows
that final sort. For `Nat` and `Empty` the message is the whole type.
For `Id (Ty : Type 0)` the formation is a function and the message still
shows `Type 0`. The same sentence is in the stretch checker.

## Phase 1. Surface syntax to one tree

Both files are read by one parser. A declaration may end with `.` or
omit it. An inductive may end with `END` or omit it. `# LEVEL n` and
`# UNIVERSES n` are skipped. They do not change the proof. `--` comments
are skipped.

Rules:

- `LET x : T := v IN b` and `LET (x : T) := v IN b` both become the
  application `(FUN (x : T) => b) v`.
- `A -> B` becomes `FORALL (_ : A), B`, right-associative.
- `FUN (name : type) => body` and `FORALL (name : type), body`.
- Level 0 may omit the name: `FUN (Prop)` and `FORALL (Prop), ...` bind
  `_`. A written `#N` is already a de Bruijn index. Later phases leave
  that index alone.
- `REC name MOTIVE: motive METHOD ctor: body ... TARGET: target END`
  is a recursor node.
- `MATCH target MOTIVE: motive | ctor names => body END` is a match
  node. The older form `RETURN motive WITH` is the same node.
  `succ k WITH ih` appends the `WITH` names after the constructor's
  names, arguments first, then the results for recursive arguments.
- A bare `FUN`, `FORALL`, `LET`, `MATCH`, or `REC` may start an argument.
  `Prop` and `Type` may start an argument.

`MATCH` stays a match through this phase. Building the recursor needs
the method types, and those need the environment.

## Phase 2. Names to indexes, and `MATCH` to `REC`

A word is the nearest binder of that name, skipping `_`, or else a
declared constant, or else an error (`unknown name`). Binders are stored
nearest first. The type stored on a binder is the type outside that
binder. Lookup shifts it by one plus the index.

A `FUN` or `FORALL` resolves the domain, checks the spelling role, rejects
a repeated outer name or a name already declared, then resolves the body
under that binder. This is the only walk that treats a binder word as a
new binding. Later walks, including typing, use the word for printing.

`MATCH` becomes `REC` here:

- The target's type must be an inductive, at the right number of
  parameters and indexes.
- One branch per constructor, in constructor order.
- `method_type` (below) supplies the branch's inputs. The number of
  names must match. The error contains `method input`.
- Each branch body is resolved under those names, then wrapped in
  `FUN`s outside-in. A branch name may repeat a name from the motive.
  The two binders are not nested. A branch name may also repeat an outer
  local; the inner one is the one the body sees.

## Phase 3. The computation rules

These four rules are the rewrite loop.

Beta. The head is `FUN` applied to an argument. Replace the bound index
with that argument (`subst`), and shift the argument under binders that
the body still has.

Delta. The head is the name of a `DEF` or `THEOREM`. Replace it with the
body. Do this only for definitions. An inductive or a constructor is a
value.

Iota. The head is `REC` and the target is a constructor of that
inductive, fully applied. Take that constructor's method. Apply it to
the constructor's own arguments (not the inductive's parameters). For
each of those arguments whose type is this same inductive, at these
parameters, apply one more argument: the same `REC`, with that smaller
argument as the target. Parameters must match by normalization, so a
recursive argument of a different instance does not get an induction
hypothesis.

Eta, in `norm` only. A `FUN` whose body is some function applied to the
bound variable, and that variable is not free in the function, becomes
that function with the binder removed (`unshift`).

`equals` is string equality of `canonical(norm(...))` on both sides.

## Phase 4. Typing rules, then the string

Each form has one rule. The rule produces a type. It does not turn the
body into the statement. After the body has a type, phase 3 runs on that
type and on the statement, and phase 4 accepts the definition when the
strings are equal. The failure contains both strings and the word
`expected`.

Sort. `Prop` has type `Type 0`. `Type n` has type `Type (n + 1)`. The
ceiling is `Type 16`.

Variable. The stored type, shifted by one plus the index.

Constant. The type recorded for a definition, a constructor, or an
inductive.

Function. The domain must be a type. The body is typed under the binder.
The result is the function type.

Function type, `sort_of_pi`. The two sorts are the types of the domain
term and the codomain term. A `Prop` result yields `Prop`, including
when an input is `Type`. A `Prop` input and a `Type j` result yield
`Type j`. Otherwise the result is `Type` at the higher of the two
levels. `FORALL (Ty : Type 0), Ty` therefore has type `Type 1`.
Declaring it as `Type 0` fails. Ignoring the input's level would be
Girard's paradox: https://en.wikipedia.org/wiki/Girard%27s_paradox

Application. The function's type must compute to a function type.
Otherwise `only a function can be applied`. The argument is checked
against the domain. The result is the codomain with the argument
substituted in.

Recursor. The motive is checked (below). There is one method per
constructor, in order. Each method body is checked against `method_type`.
The type of the recursor is the motive applied to the target's indexes
and then to the target.

`method_type` is the premise of that rule. Instantiate the constructor's
type at the parameters. The method takes every proper argument, and then
one extra input for each proper argument whose type is this inductive.
The extra input is the motive at that smaller value. The conclusion is
the motive at the constructor's return indexes, applied to the
constructor. Argument types come first, then the induction hypotheses.

A motive takes the indexes, then a value of the inductive at those
indexes, and returns a sort. A `Prop` inductive that has a constructor
may only return `Prop`. The error contains `may only produce a Prop`.
`Empty` has no constructor, so a recursor on it may return `Nat`.

## Side conditions when an inductive is installed

These are checks on the formation, not steps of the rewrite loop.

The formation ends in a literal `Prop` or `Type n` after its parameters
and indexes. Each parameter and each index domain is a type.

A constructor returns the inductive. Every parameter is passed through
unchanged, as the binder that introduced it. An index of the return type
does not contain the inductive.

Strict positivity. In a constructor argument, the inductive may occur
only as the return of that argument, applied to the parameters unchanged
and to indexes that do not contain it. An argument type such as
`Bad -> Empty` for a constructor of `Bad` is rejected, because `Bad`
stands to the left of `->`. The error contains `not strictly positive`.
`succ : Nat -> Nat` is allowed: the argument type is `Nat` itself.

A `Prop` inductive with at least one constructor is marked so that phase
4 will refuse a motive whose result is `Type`. An empty inductive is not
marked.

Constructors are stored with the parameters quantified outside, so they
can be used at the top level. Positivity looks at the surface type, where
the parameters are still binders.

## Prelude

Chapter 2 and chapter 3 of the stretch checker build `Nat`, `zero`,
`succ`, `Idnat`, `reflnat`, `Empty`, `And`, and `conj` in Python. Here
they are ordinary inductives, parsed and installed by the same rules as
a file.

A prelude is installed only when the parsed tree uses one of its names
and the file does not declare that name. Mentioning `And` in a comment
does not count. A file that declares its own `Nat` does not receive the
`Nat` prelude, so chapter 4 files keep their own constructors. `Empty`
and `And` are a separate prelude from `Nat`.

`Idnat` as that prelude is the same family as:

```
INDUCTIVE Idnat : Nat -> Nat -> Type 0 WHERE
| reflnat : FORALL (a : Nat), Idnat a a
END
```

## Parity

Accepted and rejected with the snippets the two checkers' tests look for:

- Stretch chapter 1: `identity`, `identity_type`, `apply_id`; failures
  for a non-function, an unknown name, and `Type 1` where `Type 0` was
  declared.
- Stretch chapter 2, through the prelude: `add_zero_right`, `zero_add`;
  `zero` applied as a function.
- Stretch chapter 3, through the prelude: `ex_falso_nat`, `and_swap`;
  eliminating `And` into `Nat`.
- Stretch chapter 4, inductives written in the files: `id_sym`,
  `add_zero_right`, `zero_add`, `and_swap`; a non-positive constructor;
  eliminating `And` into `Nat`.
- Stretch chapter 5: `let_id`, `match_add`, the five boolean identity
  files (`notb_notb`, `andb_idem`, `orb_notb`, `andb_comm`,
  `demorgan_and`); a branch with the wrong number of names.
- The min examples `01` through `13`, including level 0, level 1, `LET`,
  `_`, a parenthesized `FUN` as an argument, and `MATCH` with `RETURN`
  and `WITH`.
- The spelling sentences from the stretch self-test, plus `INDUCTIVE nat`
  and `INDUCTIVE empty`.
- Eta contraction of `FUN (Pr : Prop) => f Pr` to `f`.

Outside this parity:

- Level dumps (`stem.levelN.txt`) and the second kernel in
  `con_leche_min` (`ElabAsk`). Those are two writings of one checker.
  The mathematical examples are the files above. Level 0 and level 1 are
  accepted when a file is already written that way.
- The same sentences on every error. The self-test checks the phrases
  both suites search for (`only a function`, `unknown name`, `Type 1`,
  `may only produce a Prop`, `not strictly positive`, `method input`,
  `names a type`, `keyword`, `one capital letter`, `lowercase`,
  `built-in type`). The rest of a message can differ.
- The stretch derivation trace. This checker prints the script under
  "Reading the steps". `--trace` adds head steps from typing, cut after
  400 notes.
- A mechanized proof that every well-typed term has exactly one normal
  string. The machine implements one strategy. The examples are what was
  run.

## Development notes

The first run accepted chapters 1 through 4 and rejected `match_add`.
The motive was `FUN (k : Nat) => Nat` and the successor branch was also
named `k`. Those are sibling binders. Typing then walked the motive
again, because the branch's type contains the motive, and the clash
check treated the printing name as a second binding of `k`.

The clash check now runs only while a word from the file is turned into
an index (phase 2, and the binders of an inductive). `push` during
typing only extends the context. That matches the stretch binder walk:
a tree that is already indexes is not asked whether its printing names
repeat.

`add` on its own type-checks in well under a second, including
`zero_add`, the boolean commutativity proof, and De Morgan. Full
normalization of those types is small once iota fires only on
constructors. The stuck recursor in `add zero n` is the point of that
proof, and it is what both strings contain.

The printed script starts from the declaration text. It drops the
keyword, the name, and the period, then splits at `:=`. Each side goes
to indexes and then through `norm`. The type of the body is computed
from the body before that normalization, and each typing step that
changes the line is printed. « » marks the redex. Prelude installation
leaves the script off.
