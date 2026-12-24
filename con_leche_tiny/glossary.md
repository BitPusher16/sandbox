# Glossary

Words from a proof file and from `con_leche_min.py`. The first line of
each entry is the level. This file is a draft. It is not part of the
checker.

```
2    names, LET, and MATCH. The file you usually write.
1    names, functions, and REC. LET and MATCH are already gone.
0    `#N`. The only `# LEVEL` that accepts.
all  legal proof syntax at every level.
code a Python name. You do not write it in a proof.
```

A level-2 file is lowered to level 1, then to level 0. Checking starts
at the file's `# LEVEL` and runs downward.

`Nat`, `zero`, `succ`, `add`, `Id`, and `refl` are defined in
`examples/02_nat_add_zero.txt`. See `name` for which types are built in.
The other example numbers are `01` identity, `03` Empty, `04` And
written with `REC`, `05` a bad application, `06` And eliminated into
Nat, `07` a non-positive inductive, `08` identity written at level 0,
`09` LET, `10` the binder `_`, `11` a file at level 1, `12` a
parenthesized `FUN` passed as an argument, `13` symmetry of `Id`.
Every keyword and symbol appears in at least one of these files.

## name

Level: all. The spelling is checked when the name is written. Once the
checker knows the type, it checks again that a capital name is a type
and a lowercase name is anything else.

A keyword is all caps and at least two letters. The list is under
`keyword`. There is no one-letter keyword.

A type name has at least two characters: one leading capital, then
lowercase letters, digits, or underscores. `Nat`, `Id`, `Empty`, `Pa`,
and `Ty` are type names. One capital letter is rejected, so `P` and `A`
are not names. The same spelling covers a type the checker provides and
a type a proof file defines. `Prop` and `Type` are already longer than
one letter.

Every other name is lowercase: `zero`, `succ`, `add`, `refl`, `n`, `p`,
`identity_prop`. An unused binder may put one underscore in front of
that lowercase name, as in `_k`. The binder `_`, with nothing after it,
is anonymous. You may repeat it, and you cannot mention it. See `_`.

`Prop` and `Type` are the only built-in types. You write `Type` with a
universe level, as in `Type 0` or `Type 1`. Those are one family. The
headers `# LEVEL` and `# UNIVERSES` are built in too. They are keywords,
so they are all caps, and a file has no choice about their spelling.
The environment starts empty, so `Nat`, `Id`, `Empty`, and `And` exist
only after a file defines them (examples/02, examples/03, examples/04).
`#N` is a level-0 local variable.

A name with one leading capital has a type that is `Prop` or `Type n`,
or the name is an inductive. `Pa : Prop` and `Ty : Type 0` are types.
`n : Nat`, `p : Pa`, `zero : Nat`, and `add` are lowercase.
`identity_prop` has a function type, and that function type is a
proposition, so the name stays lowercase. An inductive is a type even
when its formation is a function, which is why `Id` has a capital and
`refl` stays lowercase.

`fun` is the keyword `FUN`. `prop` and `type` are the built-in types
`Prop` and `Type`. A lowercase `nat` is a legal name, and the inductive
in examples/02 is `Nat`.

## LEVEL

Level: all, as the header `# LEVEL N` with N equal to 0, 1, or 2.
This keyword is built in. It is not the N in `Type N`.

Where checking of the proof file starts. A level-2 file runs elaborate,
then bind_names, then the kernel. A level-0 file runs only the kernel.
Each of those steps is a pass. `--dump-layers` writes one proof per
`# LEVEL`.

## UNIVERSES

Level: all, as the header `# UNIVERSES N` with N from 0 to 32.
This keyword is built in.

How large a universe level `Type N` may use. `# UNIVERSES 0` still
allows `Type 0`, and the checker may still give `Type 0` the type
`Type 1` internally. `Type n` is a sort. A Grothendieck universe is
the set-theory object in the module docstring, not syntax.

## term

Level: all. One node of the proof syntax.

A `DEF`, `THEOREM`, or `INDUCTIVE` line is not a term. The declared
type and the body are terms. `FUN (Pa : Prop) => FUN (p : Pa) => p` is a
term (examples/01). So is `zero`, so is `Nat`, and so is `Type 0`. A
type is a term that has a sort. See `type and sort`.

Which forms you may write depends on `# LEVEL`. Level 2 may write
`LET` and `MATCH`. Level 0 writes a local as `#N`. The code stores a
term as one of `Sort`, `BVar`, `Const`, `RawVar`, `Pi`, `Lam`, `App`,
`Let`, `Match`, or `Rec`.

## Prop

Level: all.

`Prop` and `Type` are the only built-in types. See `name`. The sort of
propositions. Impredicative: a function into Prop is itself
a Prop, however large the input is. `FORALL (Pa : Prop), Pa -> Pa` is a
Prop (examples/01).

## Type

Level: all. Written `Type N`. This entry is the keyword.

`Type` and `Prop` are the only built-in types. See `name`. `Type 0`,
`Type 1`, and the rest are that one family. The sort of data.
Predicative: from `Ty : Type i` and `Uy : Type j`, a
function from `Ty` to `Uy` lives at `Type` of the higher of `i` and `j`.
`Type 0` is not `Type 1`. There is no cumulativity. `Nat` and `Id` in
examples/02 are types that live in `Type 0`. When the file's ceiling
allows it, the term `Type 0` has type `Type 1`.

## type

Level: all.

`Nat` is a type. `Pa -> Pa` is a type. `Prop` is a type, and so is
`Type 0`. A colon gives a term a type: `zero : Nat`, and `Nat : Type 0`.
You write that after a binder or on a definition, as in `(n : Nat)` and
`DEF add : Nat -> Nat -> Nat`. A term is a type when it has a sort.
See `sort`, `type and sort`, and `declared type`. `infer` finds the
type of a term. `check` tests one.

## sort

Level: all. Code name: `Sort`.

`Prop`, or `Type n`. A term is a type when it has a sort. `Nat` has
type `Type 0`. `Pa -> Pa` has type `Prop`. The final result of an
inductive, after parameters and indices, must be exactly `Prop` or
`Type n`. Which terms have a type, and which of those have a sort,
is under `type and sort`.

## type and sort

Level: all. Code: `infer`, and `_as_sort` on `Kernel` and `ElabAsk`.

A term the checker accepts has one type. `infer` returns the term
together with that type. `zero zero` is rejected (examples/05), so
the checker gives it no type.

That type is a sort when it is `Prop` or `Type n`. The term is then
a type, and the sort is its type. `Nat` has type `Type 0`, so `Nat`
is a type and its sort is `Type 0`. `zero` has type `Nat`. `Nat` is
not `Prop` or `Type n`, so `zero` has no sort.

`_as_sort` runs `infer` and then makes that test. The checker uses it
wherever a term has to be a type: a declared type, the type on a
binder, a parameter, an index, and a constructor argument. When the
type is not a sort, the error says the term must be a type and shows
the type `infer` found.

Every sort is a type. `Prop` has type `Type 0`. `Type n` has type
`Type (n + 1)`, so `Type 0` has type `Type 1`. A type need not be a
sort. `Nat` and `Pa -> Pa` are types, and neither term is `Prop` or
`Type n`.

The type of an accepted term is always itself a type, so that type
has a sort even when the original term does not. `infer` of `zero`
returns `Nat`. `infer` of `Nat` returns `Type 0`. `infer` of
`Type 0` returns `Type 1`. `# UNIVERSES 0` still allows the last
step. The file does not write `Type 1`.

```
term                    type        sort
zero                    Nat         none
Nat                     Type 0      Type 0
Type 0                  Type 1      Type 1
Prop                    Type 0      Type 0
p, a proof of Pa        Pa          none
Pa                      Prop        Prop
Pa -> Pa                Prop        Prop
FUN (p : Pa) => p       Pa -> Pa    none
```

`zero` and `Nat` are from examples/02. `Pa`, `Pa -> Pa`, and the
function are the body and the type of `identity_prop` in examples/01.
The function has type `Pa -> Pa`. That type is a proposition, so the
function has no sort. `Pa -> Pa` has sort `Prop`.

`sort_of_pi` does not answer a question about an arbitrary term.
While checking a `FORALL` or an arrow, the checker already has the
sort of the input and the sort of the output. `sort_of_pi` combines
those two into the sort of the function type. An output of `Prop`
makes the function type a `Prop`. An output of `Type` lives at the
higher universe level of the two, and an input of `Prop` does not
raise that level.

## FORALL

Level: all. Code name: `Pi`. Level 0 writes the binder with no name.

A type, written with `FORALL`, whose output may mention the input.
`FORALL (Pa : Prop), Pa -> Pa` (examples/01). Level 0 writes
`FORALL (Prop), #0 -> #1` (examples/08): the arrow binds a proof that
is not mentioned, so the proposition moves from `#0` to `#1`.

## FUN

Level: all. Code name: `Lam`. Level 0 writes the binder with no name.

A function. `FUN (Pa : Prop) => FUN (p : Pa) => p` (examples/01). Level 0
writes `FUN (Prop) => FUN (#0) => #0` (examples/08). The body `#0` is
the inner binder, the proof. The `#0` in `FUN (#0)` is that binder's
type, and it is the outer proposition.

## ->

Level: all.

A type, written with `->`, whose bound variable is not used. `Ty -> Uy` means
`FORALL (_ : Ty), Uy`. It is right-associative and weaker than
application, so `Ty -> Uy -> Vy` is `Ty -> (Uy -> Vy)`. At level 0 the
printer uses `->` only when `#0` is not free. `Pa -> Pa` at level 0 is
`#0 -> #1`, not `#0 -> #0` (examples/08).

## application

Level: all. Code name: `App`.

Two terms side by side: `f a`, or `add n zero`. It stops at a keyword,
so a function passed as an argument needs parentheses. `zero zero`
fails at level 0 because `zero` has type `Nat`, which is not a function
(examples/05). Elaboration does not make that check.

## keyword

Level: all.

`FUN`, `FORALL`, `LET`, `IN`, `MATCH`, `RETURN`, `WITH`, `END`, `REC`,
`MOTIVE`, `METHOD`, `TARGET`, `INDUCTIVE`, `DEF`, `THEOREM`, `WHERE`,
`LEVEL`, `UNIVERSES`, `Type`, `Prop`. An application stops at every one
of these except `Type` and `Prop`, so `f Prop` and `f Type 0` are
applications. The symbols are `( ) := : , | -> => -- #`, the level-0
form `#N`, and the nameless binder `_`. `python con_leche_min.py --syntax`
prints the list the checker uses. `python con_leche_min.py --grammar`
prints how those marks combine.
`Type` and `Prop` are written with one leading capital because they are
the built-in types. Every other keyword is all caps. See `name`.
`FUN`, `FORALL`, `LET`, `MATCH`, and `REC` need parentheses when
passed as an argument. A keyword cannot be a binder name.

## LET

Level: written at 2. Gone at 1 and 0.

`LET (x : Ty) := value IN body` becomes `(FUN (x : Ty) => body) value`.
The kernel only has to know functions. In examples/09, `LET (q : Pa) := p IN q`
is `(FUN (q : Pa) => q) p` at level 1.

## MATCH

Level: written at 2. Gone at 1 and 0. It becomes `REC`.

```
MATCH m RETURN (FUN (_k : Nat) => Nat) WITH
| zero => n
| succ k WITH ih => succ ih
END
```

One target, a `RETURN` motive, and one branch per constructor, in
order. Names before `WITH` are the constructor's arguments. Names after
`WITH` are the recursive results, one per recursive argument. Building
the `REC` asks `ElabAsk` for the type of each branch argument. The
questions are not acceptance (examples/02).

## REC

Level: all. This is the form level 0 checks.

The eliminator of one inductive. examples/04 writes it by hand:

```
REC And
  MOTIVE: FUN (_w : And Pa Qa) => And Qa Pa
  METHOD conj: FUN (p : Pa) => FUN (q : Qa) => conj Qa Pa q p
  TARGET: w
END
```

A `REC` on a constructor computes by iota. A definition may not call
itself. Recursion is this form only.

## MOTIVE

Level: all. On `MATCH`, the term after `RETURN`. On `REC`, the line
`MOTIVE:`.

A function of the indices and the value, saying what the elimination
produces. Its shape is `FORALL indices, Ind params indices -> Sort`.
The type of the whole `REC` is the motive applied to the real indices
and the target. For `add`, the motive is `FUN (_k : Nat) => Nat`, and
the type of `ih` on the succ branch stays the unreduced term
`(FUN (_k : Nat) => Nat) k` (examples/02).

## METHOD

Level: all, as the `REC` line `METHOD ctor:`. A `MATCH` branch is the
same thing before elaboration.

One method per constructor, in order. The body is a function of the
constructor's arguments and then of one recursive result per recursive
argument. `Empty` has no constructors, so its `REC` has no method lines
(examples/03).

## TARGET

Level: all. The value eliminated by `MATCH` or `REC`.

On `MATCH`, it is the term after `MATCH`.
On `REC`, it is the line `TARGET:`. In examples/02 the target is `m`.
In examples/04 the target is `w`.

## INDUCTIVE

Level: all.

A new type together with its constructors.

```
INDUCTIVE Id (Ty : Type 0) : Ty -> Ty -> Type 0 WHERE
| refl : FORALL (a : Ty), Id Ty a a
```

No mutual inductives and no nested inductives. The name is in the
environment before the type of each constructor is checked, so
`succ : Nat -> Nat` can mention `Nat`.

## constructor

Level: all.

One way to build a value of an inductive. `zero` and `succ` build a
`Nat`. `refl` builds an `Id`. A constructor's result must be the
inductive applied to its parameters unchanged, then to indices.

## parameter

Level: all.

A binder before the colon of an inductive. Every constructor uses the
same parameters. In `Id`, `Ty` is the only parameter. `Nat` has none. A
recursive argument must pass those parameters unchanged.

## index

Level: all. Not a `#N`. See `#N`.

An argument after the colon and before the sort. Constructors may pick
different indices. `Id Ty a a` has parameter `Ty` and indices `a`, `a`.
`refl` chooses both indices to be the same `a`. `Nat` has no indices.
The code name `family` is that whole part after the colon: the indices
and the final sort together.

## #N

Level: 0 only. Levels 1 and 2 reject it. Code name: `BVar`. A de Bruijn
index is this, not an inductive index.

A local variable, written as how many binders to skip. `#0` is the
nearest binder. In `FORALL (Prop), #0 -> #1` (examples/08), `#1` is the
proposition and the arrow's own binder is not mentioned. The kernel
does not rename variables. `shift` and `subst` maintain these numbers.

## DEF

Level: all.

A named value, `DEF name : Ty := term`. Level 0 checks that the body
has the declared type, the term after the colon. The body may not mention the name
being defined. Walk an inductive with `MATCH` or `REC` instead.

## THEOREM

Level: all.

A `DEF` that the success message prints as `proved NAME : Ty`. It
does not have to live in Prop. `add_zero_right` is a theorem whose type
is an `Id`, and `Id` lives in `Type 0` (examples/02).

## declared type

Level: written at every level, after `:` on a `DEF` or `THEOREM`.
Checked at level 0.

The term after the colon in `DEF name : Ty`. Level 0 checks that the body has that type.
The success line prints it with names when the checked term still has
them. The level-0 file prints indices:
`FORALL (Nat), Id Nat (add #0 zero) #0`.

## binder

Level: all. Levels 1 and 2 write `(name : Ty)`. Level 0 writes `(Ty)`
and stores the name as `_`.

The term after the colon is a type. The binder introduces a local variable: `FUN`, `FORALL`,
`LET`, an inductive parameter, or a `MATCH` branch. A binder may not
reuse a name that is already local or global, so a level-1 dump
resolves the same way again. `_` may be repeated. See `_`.

## local

Level: written at 1 and 2. Level 0 writes `#N`.

A name introduced by a binder that is still open. The name walk turns
it into a `BVar`. In `FUN (n : Nat) => refl Nat n` (examples/02), `n`
is local. `k` and `ih` on the succ branch are local too. At level 0
the theorem's `n` is `#0`.

## global

Level: all. The name is still a name at level 0. Code name: `Const`.

An inductive, a constructor, or a `DEF` already in the environment.
The name walk turns a use into a `Const`. In `refl Nat n`, `refl` and
`Nat` are global and `n` is local. While the type of a constructor is
checked, the inductive being defined counts as global, which is why
`succ : Nat -> Nat` is allowed.

## _

Level: 1 and 2, as a binder name. Mentioning `_` is an error.

A binder you do not use. Writing `_` by itself makes an anonymous
binder. It is not a keyword. `--syntax` prints it with the other
special symbols. examples/10 writes it twice. `FUN (_k : Nat) => Nat` instead binds the lowercase name `_k`,
with one underscore in front, and the body `Nat` does not mention it
(examples/02). See `name`. Level 0 files write no binder names. In
memory those binders are stored as `_` even when the body uses `#0`,
so "the name is `_`" is the wrong test for an arrow.

## elimination

Level: the syntax is `MATCH` (level 2) or `REC` (all levels). The Prop
restriction is checked at level 0.

Using a value of an inductive by providing a motive and one method per
constructor. A Prop inductive that has a constructor eliminates only
into Prop (examples/04 is allowed, examples/06 is not). `Empty`, a Prop
with no constructors, eliminates into any sort (examples/03). There is
no singleton elimination. Eliminating `Nat` into `Nat`, as `add` does,
is allowed because `Nat` lives in `Type 0`.

## strict positivity

Level: checked at level 0. Elaboration records the inductive and does
not check this.

The inductive may occur as a constructor argument (`Nat`, `Id Ty a a`),
with its parameters passed unchanged. It may not occur in the input of
a function, and it may not occur inside another argument. A functional
recursive argument (`Ty -> Ind`) is rejected. `(Bad -> Empty) -> Bad`
is rejected (examples/07). The error points at the constructor line.

## iota

Level: a level-0 rule. `ElabAsk` has a copy, used while answering a
match question, and that copy does not accept the proof.

`REC` aimed at a constructor becomes that constructor's method.
`add n zero` computes to `n`, so `refl Nat n` proves
`Id Nat (add n zero) n` (examples/02). The code is `_whnf_rec`.

## elaborate

Level: code. The pass from level 2 to level 1.

Turns `LET` into a function application and `MATCH` into `REC`, and
writes a whole level-1 proof. It does not check positivity, and it
does not check a body against its declared type.

## ElabAsk

Level: code, used only by level 2.

A copy of `Kernel`. `MATCH` asks it which inductive the target has
and what type each branch argument has. It does not accept a proof.
Keep it in sync with `Kernel`. It alone has `remember_def` and
`force_def`, so a later match can ask about a definition level 0 has
not checked yet. Its name walk is `resolve_level2`.

## bind_names

Level: code. The pass from level 1 to level 0.

Turns every local name into a `#N` and every global name into a
`Const`, through `resolve_level1`. An unknown name, a repeated name,
or a leftover `LET` or `MATCH` fails here. A definition that mentions
its own name becomes a `Const` and is left for the kernel to reject.

## Kernel

Level: code. Level 0. The only acceptance check.

`check_program` runs `Kernel` on a proof file whose locals are already
`#N`. `resolve_level0` links a global name (`Nat`, `zero`, `add`) to
a `Const`. `sort_of_pi`, `lookup`, `conv`, reduction, and iota live
here. `ElabAsk` is a copy of these methods for level-2 questions.

## context

Level: code. `Kernel` and `ElabAsk` both use it. The helpers `_push`,
`_param_ctx`, and `_Note` are shared, not copied.

The open binders. The environment (`Env`) is the other table: declared
inductives, constructors, and defs. `#0` is the nearest binder. Each
binder stores the type
of its variable, as that type is seen from outside the binder. Looking
up binder `i` shifts it by `i + 1`. In `FUN (p : Pa) => p` with
`Pa : Prop`, the type stored for `p` is `#0`, which stands for `Pa`.
Lookup shifts it to `#1`. That is `Pa` once `p` itself occupies `#0`.

## whnf

Level: code. `Kernel` and `ElabAsk`.

Weak head normal form. Reduce a term only until its outer shape is a
sort, a function, a constructor, or an application that is stuck. Do
not look under binders or inside arguments. Enough for conversion to
decide whether two terms compute to the same outer term.

## conversion

Level: code name `conv`. Level 0 accepts a body by conversion with the
declared type. `ElabAsk` uses the same test for match questions.

Compare weak-head forms, then the corresponding parts. Two `FORALL`s
are compared as `FORALL`s. A lone `FUN` is compared by applying the
other term to a fresh `#0`. That is eta for functions. A `REC` on a
constructor is already simplified by iota before this comparison.

## shift, subst

Level: code. Shared by `Kernel` and `ElabAsk`. Not copied. These
functions do not decide a type.

`shift` adds to every free `#N` at least some cutoff, so a term moved
under new binders still points at the same outer variables. `subst`
replaces `#0` with a term and decreases the free `#N` above it.
Level 1 turns the proof's local names into the `#N` these functions
walk. Level 2 also builds `#N` while `ElabAsk` answers a `MATCH`
question, and then calls `shift` and `subst`.

## infer, check

Level: code. `Kernel` and `ElabAsk`. Copies, kept in sync.

`infer` returns a term and its type. `check` tests that a term has a
given type. Level 0 `check` of a `DEF` body against its declared type
is part of accepting the file. The same methods on `ElabAsk` only
answer a `MATCH` question. The line `proof checked` means the file
was accepted.

## RawVar, BVar, Const

Level: code forms of a name.

`RawVar` is a name the parser has not classified. Levels 1 and 2 parse
both locals and globals this way. The name walk turns a local into a
`BVar` (`#N`) and a global into a `Const` (the name `Nat` or `zero`).
Level 0 files already write locals as `#N`, so `resolve_level0` mostly
links globals. It still uses a local list while walking the parameters
of one inductive.

## Not words in this checker

No `axiom`, no `sorry`, and no proof search. Also left out: the axiom
of choice, excluded middle, propositional extensionality, quotient
types, definitional proof irrelevance, universe cumulativity, universe
polymorphism, and an impredicative `Type`.
