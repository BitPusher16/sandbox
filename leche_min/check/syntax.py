"""Reading and printing.  Nothing here decides whether a proof is right.

A file is text.  The parser turns it into TREES, and the printer turns trees
back into text.  check.py works only with the trees.

There is ONE kind of tree, the expression, used for everything: numbers,
functions, statements ("propositions") and proofs.
"""
import re
from dataclasses import dataclass, field, fields, replace


class ProofError(Exception):
    def __init__(self, message, pos=(1, 1)):
        super().__init__(message)
        self.pos = pos                       # (line, column) in the file


# ------------------------------------------------------------ the expressions
@dataclass(frozen=True)
class Expr:
    pos: tuple = field(default=(1, 1), compare=False, kw_only=True)

@dataclass(frozen=True)
class Var(Expr):            # a name:  x   add   Nat   zero
    name: str

@dataclass(frozen=True)
class Sort(Expr):           # Prop (the type of statements) or Type (of data types)
    name: str

@dataclass(frozen=True)
class App(Expr):            # use a function on ONE argument:  f(a)
    fun: Expr               # f(a, b) is stored as App(App(f, a), b)
    arg: Expr

@dataclass(frozen=True)
class Fun(Expr):            # FUN (x : domain) => body        a function
    name: str
    domain: Expr
    body: Expr

@dataclass(frozen=True)
class Arrow(Expr):          # (x : domain) -> result          the type of functions
    name: str               # if result never mentions x, printed domain -> result,
    domain: Expr            # which for statements reads "domain implies result"
    result: Expr

@dataclass(frozen=True)
class Eq(Expr):             # left = right                    a statement
    left: Expr
    right: Expr

@dataclass(frozen=True)
class Refl(Expr):           # REFL(a) or bare REFL
    of: Expr = None

@dataclass(frozen=True)
class Sym(Expr):
    proof: Expr

@dataclass(frozen=True)
class Trans(Expr):
    first: Expr
    second: Expr

@dataclass(frozen=True)
class Cong(Expr):
    fun: Expr
    proof: Expr

@dataclass(frozen=True)
class Case:                 # CASE ctor(fields) WITH results: body
    ctor: str
    fields: tuple
    results: tuple
    body: Expr
    pos: tuple = (1, 1)

@dataclass(frozen=True)
class Match(Expr):          # MATCH name  CASE ...  CASE ...  END
    name: str
    cases: tuple

@dataclass(frozen=True)
class Proved(Expr):         # <statement>  "a proof of this has been checked"
    statement: Expr         # appears only in printed output, never in files


def child_names(t):
    """Which fields of a tree are themselves trees."""
    return [f.name for f in fields(t)
            if f.name != "pos" and isinstance(getattr(t, f.name), Expr)]

def children(t):
    return [getattr(t, n) for n in child_names(t)]

def with_child(t, i, new):
    return replace(t, **{child_names(t)[i]: new})


# ------------------------------------------------------------- names in trees
def free_names(t):
    """Names used in t that are not introduced inside t itself."""
    if isinstance(t, Var):
        return {t.name}
    if isinstance(t, (Fun, Arrow)):
        inner = t.body if isinstance(t, Fun) else t.result
        return free_names(t.domain) | (free_names(inner) - {t.name})
    return set().union(*[free_names(c) for c in children(t)])

def substitute(t, env):
    """Replace names by expressions:  env = {"x": some expression}."""
    if isinstance(t, Var):
        return env.get(t.name, t)
    if isinstance(t, (Fun, Arrow)):
        part = "body" if isinstance(t, Fun) else "result"
        inner, name = getattr(t, part), t.name
        rest = {k: v for k, v in env.items() if k != name}
        incoming = set().union(*[free_names(v) for v in rest.values()])
        if name in incoming:     # rename, so the incoming name isn't captured
            new = name
            while new in incoming | free_names(inner):
                new += "'"      # users cannot type this, so it is fresh
            inner, name = substitute(inner, {name: Var(new)}), new
        return replace(t, name=name, domain=substitute(t.domain, env),
                       **{part: substitute(inner, rest)})
    for i, c in enumerate(children(t)):
        t = with_child(t, i, substitute(c, env))
    return t


# ------------------------------------------------------------------- printing
def show(t, mark=None):
    """Return (text, span).  span = where the subtree at path `mark` was printed,
    so that the checker can underline it.  A path is a list of child numbers."""
    out, span = [], [0, 0]

    def put(s):
        out.append(s)

    def go(t, path, wrap=()):
        start = len("".join(out))
        brackets = isinstance(t, wrap)
        if brackets:
            put("(")
        here = lambda i, wrap=(): go(children(t)[i], path + (i,), wrap)
        if isinstance(t, (Var, Sort)):
            put(t.name)
        elif isinstance(t, App):             # print App(App(f,a),b) as f(a, b)
            args, head, p = [], t, path
            while isinstance(head, App):
                args.insert(0, (head.arg, p + (1,)))
                head, p = head.fun, p + (0,)
            go(head, p, (Fun, Arrow, Eq))
            put("(")
            for i, (a, ap) in enumerate(args):
                put(", " if i else "")
                go(a, ap)
            put(")")
        elif isinstance(t, Fun):
            put("FUN (%s : " % t.name); here(0); put(") => "); here(1)
        elif isinstance(t, Arrow):
            if t.name in free_names(t.result):
                put("(%s : " % t.name); here(0); put(")")
            else:
                here(0, (Arrow, Fun))
            put(" -> "); here(1)
        elif isinstance(t, Eq):
            here(0, (Arrow, Fun, Eq)); put(" = "); here(1, (Arrow, Fun, Eq))
        elif isinstance(t, Proved):
            put("<"); here(0); put(">")
        elif isinstance(t, Match):
            put("MATCH " + t.name)       # in full, on one line
            for c in t.cases:
                put(" CASE " + c.ctor)
                if c.fields:
                    put("(%s)" % ", ".join(c.fields))
                if c.results:
                    put(" WITH " + ", ".join(c.results))
                put(": " + text(c.body))
            put(" END")
        else:                                # REFL SYM TRANS CONG
            put(type(t).__name__.upper())
            if children(t):
                put("(")
                for i in range(len(children(t))):
                    put(", " if i else "")
                    here(i)
                put(")")
        if brackets:
            put(")")
        if path == mark:
            span[:] = [start, len("".join(out))]

    go(t, ())
    return "".join(out), span

def text(t):
    return show(t)[0]


# -------------------------------------------------------------------- parsing
KEYWORDS = {"TYPE", "DEF", "THEOREM", "PROOF", "FUN", "MATCH", "CASE", "WITH",
            "END", "REFL", "SYM", "TRANS", "CONG"}
CAPITAL = re.compile(r"[A-Z][a-z][a-z0-9_]*\Z")    # types and statements
LOWER = re.compile(r"[a-z][a-z0-9_]*\Z")           # data and proofs
TOKEN = re.compile(r"\s+|#[^\n]*|->|=>|:=|\w+|.")


class Parser:
    def __init__(self, source):
        self.tokens, self.i = [], 0
        line, col = 1, 1
        for s in TOKEN.findall(source):
            if not s.isspace() and not s.startswith("#"):
                self.tokens.append((s, (line, col)))
            if "\n" in s:
                line, col = line + s.count("\n"), len(s) - s.rfind("\n")
            else:
                col += len(s)
        self.tokens.append(("<end of file>", (line, col)))

    def peek(self, ahead=0):
        return self.tokens[min(self.i + ahead, len(self.tokens) - 1)][0]

    def next(self):
        token = self.tokens[min(self.i, len(self.tokens) - 1)]
        self.i += 1
        return token

    def accept(self, s):
        if self.peek() == s:
            return self.next()

    def expect(self, s):
        found, pos = self.next()
        if found != s:
            raise ProofError("expected '%s', found '%s'" % (s, found), pos)

    def name(self):
        s, pos = self.next()
        if s in KEYWORDS or not (CAPITAL.match(s) or LOWER.match(s)):
            raise ProofError("'%s' is not a valid name: use all lowercase, or one "
                             "capital followed by lowercase letters" % s, pos)
        return s, pos

    def many(self, item):
        """item, item, ...  inside parentheses."""
        self.expect("(")
        found = [item()]
        while self.accept(","):
            found.append(item())
        self.expect(")")
        return found

    def binder(self):
        name, pos = self.name()
        self.expect(":")
        return name, self.expr(), pos

    def body(self):
        """What may follow PROOF, := or a CASE colon: the only places for MATCH."""
        pos = self.tokens[min(self.i, len(self.tokens) - 1)][1]
        if self.accept("MATCH"):
            return self.match(pos)
        if self.accept("FUN"):
            return self.function(pos, self.body)
        return self.expr()

    def function(self, pos, body):
        self.expect("(")
        name, domain, _ = self.binder()
        self.expect(")")
        self.expect("=>")
        return Fun(name, domain, body(), pos=pos)

    def expr(self):
        pos = self.tokens[min(self.i, len(self.tokens) - 1)][1]
        if self.accept("FUN"):
            return self.function(pos, self.expr)
        if self.peek() == "MATCH":
            raise ProofError("MATCH may only be a whole body, a whole CASE, or "
                             "the body of such a FUN", pos)
        if self.peek() == "(" and self.peek(2) == ":":
            self.next()
            name, domain, _ = self.binder()
            self.expect(")")
            self.expect("->")
            return Arrow(name, domain, self.expr(), pos=pos)
        left = self.application()
        if self.accept("="):
            left = Eq(left, self.application(), pos=pos)
        if self.accept("->"):                # A -> B: the name "_" is never used
            return Arrow("_", left, self.expr(), pos=pos)
        return left

    def application(self):
        e = self.atom()
        while self.peek() == "(":
            for a in self.many(self.expr):
                e = App(e, a, pos=e.pos)
        return e

    def atom(self):
        s, pos = self.tokens[min(self.i, len(self.tokens) - 1)]
        if self.accept("("):
            e = self.expr()
            self.expect(")")
            return e
        if s in ("Prop", "Type"):
            self.next()
            return Sort(s, pos=pos)
        if s == "REFL":
            self.next()
            args = self.many(self.expr) if self.peek() == "(" else []
            if len(args) > 1:
                raise ProofError("REFL takes at most one argument", pos)
            return Refl(*args, pos=pos)
        if s in ("SYM", "TRANS", "CONG"):
            self.next()
            kind, count = {"SYM": (Sym, 1), "TRANS": (Trans, 2), "CONG": (Cong, 2)}[s]
            args = self.many(self.expr)
            if len(args) != count:
                raise ProofError("%s takes %d argument(s)" % (s, count), pos)
            return kind(*args, pos=pos)
        return Var(self.name()[0], pos=pos)

    def match(self, pos):
        name = self.name()[0]
        cases = []
        while self.accept("CASE"):
            ctor, at = self.name()
            names = self.many(lambda: self.name()[0]) if self.peek() == "(" else []
            results = []
            if self.accept("WITH"):
                results.append(self.name()[0])
                while self.accept(","):
                    results.append(self.name()[0])
            self.expect(":")
            cases.append(Case(ctor, tuple(names), tuple(results), self.body(), at))
        self.expect("END")
        return Match(name, tuple(cases), pos=pos)

    def declarations(self):
        """Yield ("TYPE", name, constructors, pos)
              or (keyword, name, parameters, type, body, pos)."""
        while self.peek() != "<end of file>":
            word, at = self.next()
            if word == "TYPE":
                name, pos = self.name()
                self.expect("=")
                ctors = []
                while True:
                    ctor, cpos = self.name()
                    fs = self.many(lambda: self.name()[0]) if self.peek() == "(" else []
                    ctors.append((ctor, fs, cpos))
                    if not self.accept("|"):
                        break
                yield "TYPE", name, ctors, pos
            elif word in ("DEF", "THEOREM"):
                name, pos = self.name()
                params = self.many(self.binder) if self.peek() == "(" else []
                self.expect(":")
                declared = self.expr()
                self.expect(":=" if word == "DEF" else "PROOF")
                body = self.body()
                self.expect("END")
                yield word, name, params, declared, body, pos
            else:
                raise ProofError("expected TYPE, DEF or THEOREM", at)
