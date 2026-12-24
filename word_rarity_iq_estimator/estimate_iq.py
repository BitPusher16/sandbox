#!/usr/bin/env python3
"""Estimate an IQ-like score from the rarity of words in a feed of posts.

Each input file is one media source. Posts are separated by a line that is
exactly eight dashes:

    post one
    --------
    post two

The score uses Twitter word frequencies from WorldLex (Gimenes & New, 2016),
the cleaned US English list Eng_US.Freq.3.Hun.txt. Two other lists were
downloaded and set aside. Peter Norvig's Google Web Trillion Word Corpus
counts treat casual words such as "awesome" and "dude" as fairly rare, so
ordinary posts look more sophisticated than they are. The OpenSubtitles top
50,000 (hermitdave, 2018) matches spoken English, and it cuts off the rare
words this heuristic is built on.

WorldLex records how often a spell-checked word appeared on Twitter in 2012
(about 31 million tokens in the cleaned list). Rarity is the Zipf scale of
van Heuven, Mandera, Keuleers, and Brysbaert (2014): log10 of the count per
billion words. A Zipf of 7 is ubiquitous. A Zipf of 3 is about one occurrence
per million words. Lower is rarer.

Function words are dropped. Tokens that are not in the list (names, slang,
typos) are skipped rather than treated as rare, and the skip rate is printed.
A spell-checked word that shows up in the blog or news columns and never on
Twitter is kept, and its Zipf is capped at the Twitter hapax floor so an
absence from Twitter counts as rare.

People share the common half of their vocabulary, so the score is the mean
Zipf of the rarer half of scored content words. That mean is placed on an
IQ-like scale with these anchors: casual wording (Zipf about 5.6) lands near
90, news and ordinary commentary (Zipf about 4.3) near 105, and analytical
writing (Zipf about 2.9) near 123. The list runs out of rarer spell-checked
words around Zipf 1.5, which this scale reads as about 140.

The number describes the wording in the file. It is a heuristic for comparing
feeds, scaled so that everyday prose sits near the middle of the usual IQ
range.
"""

from __future__ import annotations

import argparse
import math
import random
import re
import statistics
import sys
from dataclasses import dataclass, field
from pathlib import Path

DATA_PATH = Path(__file__).resolve().parent / "data" / "Eng_US.Freq.3.Hun.txt"

# IQ = ANCHOR_IQ + (ANCHOR_ZIPF - rarer_half_zipf) * IQ_PER_ZIPF
ANCHOR_ZIPF = 5.6
ANCHOR_IQ = 90.0
IQ_PER_ZIPF = 12.0

# One occurrence in the cleaned Twitter sample is about Zipf 1.51.
TWITTER_HAPAX_ZIPF = 1.50
MIN_CONTENT_WORDS = 8
BOOTSTRAP_SAMPLES = 500
BOOTSTRAP_SEED = 0
RARE_WORD_ROWS = 12

TOKEN_RE = re.compile(r"[a-z]+(?:'[a-z]+)?", re.IGNORECASE)
URL_RE = re.compile(r"https?://\S+|www\.\S+", re.IGNORECASE)
MENTION_RE = re.compile(r"@\w+")

STOPWORDS = frozenset(
    """
    a an the of and or but if as at by for from in into on onto to with
    without within than then so such that this these those there here when
    where while because what which who whom whose why how not no nor yes oh ok okay
    just very really also too only about up down out off over under again
    i me my mine myself you your yours yourself yourselves he him his
    himself she her hers herself we us our ours ourselves they them their
    theirs themselves it its itself am is are was were be been being do does
    did doing done have has had having can could should would will shall may
    might must dont doesn't don't doesnt didnt didn't cant can't cannot
    couldnt couldn't wont won't wouldnt wouldn't shouldnt shouldn't isnt
    isn't arent aren't wasnt wasn't werent weren't im i'm ive i've i'll
    i'd youre you're youve you've youll you'll youd you'd hes he's shes
    she's its it's were we're weve we've we'll we'd theyre they're
    theyve they've theyll they'll theyd they'd lets let's thats that's
    theres there's heres here's whats what's whos who's
    """.split()
)


@dataclass
class Post:
    index: int
    preview: str
    considered: int
    oov: int
    zipfs: list[float]
    score: "Score | None"


@dataclass
class Score:
    n: int
    half_n: int
    zipf: float
    iq: float


@dataclass
class FeedReport:
    label: str
    posts: list[Post]
    zipfs: list[float]
    considered: int
    oov: int
    score: Score | None
    sampling_iq: tuple[float, float] | None
    rare_words: list[tuple[str, float, int, int]] = field(default_factory=list)


def zipf_to_iq(zipf: float) -> float:
    return ANCHOR_IQ + (ANCHOR_ZIPF - zipf) * IQ_PER_ZIPF


def shown_iq(iq: float) -> int:
    return int(round(iq))


def wording_label(iq: float) -> str:
    # Use the same integer the report prints, so the label matches the number.
    shown = shown_iq(iq)
    if shown < 85:
        return "very simple wording"
    if shown < 100:
        return "casual, everyday wording"
    if shown < 110:
        return "plain news or ordinary commentary"
    if shown < 120:
        return "mixed or more formal wording"
    if shown < 130:
        return "analytical, technical, or literary wording"
    return "unusually dense vocabulary for this scale"


def load_lexicon(path: Path) -> dict[str, float]:
    if not path.is_file():
        raise SystemExit(f"Word frequency list not found: {path}")
    lexicon: dict[str, float] = {}
    with path.open(encoding="utf-8", errors="replace") as handle:
        header = handle.readline().rstrip("\n").split("\t")
        header = [name.rstrip(".") for name in header]
        column = {name: i for i, name in enumerate(header)}
        needed = ("TwitterFreqPm", "BlogFreqPm", "NewsFreqPm")
        missing = [name for name in needed if name not in column]
        if missing:
            raise SystemExit(f"Unexpected WorldLex header, missing {missing}")

        def cell(parts: list[str], name: str) -> float:
            try:
                return float(parts[column[name]])
            except (IndexError, ValueError):
                return 0.0

        for line in handle:
            parts = line.rstrip("\n").split("\t")
            if not parts or not parts[0]:
                continue
            word = parts[0].lower()
            twitter_pm = cell(parts, "TwitterFreqPm")
            if twitter_pm > 0:
                zipf = math.log10(twitter_pm) + 3.0
            else:
                others = []
                for name in ("BlogFreqPm", "NewsFreqPm"):
                    per_million = cell(parts, name)
                    if per_million > 0:
                        others.append(math.log10(per_million) + 3.0)
                if not others:
                    continue
                # Never seen on Twitter: at least as rare as a Twitter hapax,
                # and rarer still when the other columns say so.
                zipf = min(min(others), TWITTER_HAPAX_ZIPF)
            previous = lexicon.get(word)
            if previous is None or zipf > previous:
                lexicon[word] = zipf
    if len(lexicon) < 1000:
        raise SystemExit(f"Word frequency list looks empty: {path}")
    return lexicon


def split_posts(text: str) -> list[str]:
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    posts: list[str] = []
    buffer: list[str] = []
    for line in text.split("\n"):
        if line.strip() == "--------":
            posts.append("\n".join(buffer))
            buffer = []
        else:
            buffer.append(line)
    posts.append("\n".join(buffer))
    return [post for post in posts if post.strip()]


def normalize(text: str) -> str:
    text = URL_RE.sub(" ", text)
    text = MENTION_RE.sub(" ", text)
    text = text.replace("’", "'").replace("‘", "'").replace("`", "'")
    return text.lower()


def lookup(lexicon: dict[str, float], token: str) -> float | None:
    zipf = lexicon.get(token)
    if zipf is not None:
        return zipf
    if "'" not in token:
        return None
    zipf = lexicon.get(token.replace("'", ""))
    if zipf is not None:
        return zipf
    if token.endswith("'s") and len(token) > 3:
        return lexicon.get(token[:-2])
    return None


def content_zipfs(lexicon: dict[str, float], text: str) -> tuple[list[tuple[str, float]], int, int]:
    """Return scored (token, zipf) pairs, the OOV count, and the candidate count."""
    scored: list[tuple[str, float]] = []
    oov = 0
    considered = 0
    for token in TOKEN_RE.findall(normalize(text)):
        if len(token) < 3 or token in STOPWORDS:
            continue
        considered += 1
        zipf = lookup(lexicon, token)
        if zipf is None:
            oov += 1
            continue
        scored.append((token, zipf))
    return scored, oov, considered


def score_zipfs(values: list[float]) -> Score | None:
    if len(values) < MIN_CONTENT_WORDS:
        return None
    ordered = sorted(values)
    half_n = max(1, len(ordered) // 2)
    rarer = ordered[:half_n]
    zipf = sum(rarer) / half_n
    return Score(n=len(values), half_n=half_n, zipf=zipf, iq=zipf_to_iq(zipf))


def bootstrap_iq(values: list[float]) -> tuple[float, float] | None:
    if len(values) < MIN_CONTENT_WORDS:
        return None
    rng = random.Random(BOOTSTRAP_SEED)
    n = len(values)
    samples: list[float] = []
    for _ in range(BOOTSTRAP_SAMPLES):
        draw = [values[rng.randrange(n)] for _ in range(n)]
        scored = score_zipfs(draw)
        if scored is not None:
            samples.append(scored.iq)
    if not samples:
        return None
    samples.sort()
    last = len(samples) - 1
    low = samples[int(round(0.05 * last))]
    high = samples[int(round(0.95 * last))]
    return low, high


def preview(text: str, limit: int = 72) -> str:
    compact = re.sub(r"\s+", " ", text).strip()
    if len(compact) <= limit:
        return compact
    return compact[: limit - 3] + "..."


def analyze(lexicon: dict[str, float], label: str, text: str) -> FeedReport:
    raw_posts = split_posts(text)
    posts: list[Post] = []
    all_zipfs: list[float] = []
    considered = 0
    oov = 0
    word_stats: dict[str, list] = {}
    for index, raw in enumerate(raw_posts, start=1):
        pairs, post_oov, post_considered = content_zipfs(lexicon, raw)
        zipfs = [zipf for _, zipf in pairs]
        posts.append(
            Post(
                index=index,
                preview=preview(raw),
                considered=post_considered,
                oov=post_oov,
                zipfs=zipfs,
                score=score_zipfs(zipfs),
            )
        )
        all_zipfs.extend(zipfs)
        considered += post_considered
        oov += post_oov
        seen_in_post: set[str] = set()
        for token, zipf in pairs:
            stats = word_stats.get(token)
            if stats is None:
                stats = [zipf, 0, 0]
                word_stats[token] = stats
            stats[1] += 1
            if token not in seen_in_post:
                stats[2] += 1
                seen_in_post.add(token)
    rare_words = sorted(
        ((word, stats[0], stats[1], stats[2]) for word, stats in word_stats.items()),
        key=lambda item: (item[1], -item[2], item[0]),
    )[:RARE_WORD_ROWS]
    return FeedReport(
        label=label,
        posts=posts,
        zipfs=all_zipfs,
        considered=considered,
        oov=oov,
        score=score_zipfs(all_zipfs),
        sampling_iq=bootstrap_iq(all_zipfs),
        rare_words=rare_words,
    )


def percentile(values: list[float], p: float) -> float:
    ordered = sorted(values)
    if len(ordered) == 1:
        return ordered[0]
    position = (len(ordered) - 1) * p
    low = int(position)
    high = min(low + 1, len(ordered) - 1)
    weight = position - low
    return ordered[low] * (1.0 - weight) + ordered[high] * weight


def fmt_iq(iq: float) -> str:
    return str(shown_iq(iq))


def bar(count: int, scale: int) -> str:
    if count <= 0 or scale <= 0:
        return ""
    width = max(1, round(20 * count / scale))
    return "#" * width


def format_post_table(posts: list[Post]) -> list[str]:
    if not posts:
        return []
    lines = ["  Posts", f"    {'#':>4}  {'words':>5}  {'iq':>5}  text"]
    for post in posts:
        iq = fmt_iq(post.score.iq) if post.score else "-"
        lines.append(f"    {post.index:4}  {len(post.zipfs):5}  {iq:>5}  {post.preview}")
    return lines


def format_report(report: FeedReport) -> str:
    lines: list[str] = []
    scored_posts = [post for post in report.posts if post.score is not None]
    short_posts = len(report.posts) - len(scored_posts)
    lines.append(report.label)
    lines.append(
        f"  posts: {len(report.posts)} ({len(scored_posts)} scored, "
        f"{short_posts} shorter than {MIN_CONTENT_WORDS} content words)"
    )
    if report.considered:
        skip_pct = 100.0 * report.oov / report.considered
        lines.append(
            f"  content words: {len(report.zipfs)} scored, "
            f"{report.oov} skipped ({skip_pct:.0f}% out of vocabulary)"
        )
    else:
        lines.append("  content words: 0")
    lines.append("  dataset: WorldLex English Twitter frequencies (Gimenes & New 2016)")
    lines.append("")
    if report.score is None:
        lines.append(
            f"  Not enough content words to estimate "
            f"(need at least {MIN_CONTENT_WORDS} words in the list)."
        )
        lines.append("")
        lines.extend(format_post_table(report.posts))
        return "\n".join(lines)

    score = report.score
    lines.append(
        f"  IQ estimate: {fmt_iq(score.iq)}    ({wording_label(score.iq)})"
    )
    if report.sampling_iq is not None:
        low, high = report.sampling_iq
        lines.append(f"  sampling range: {fmt_iq(low)}–{fmt_iq(high)}")
    lines.append(f"  rarer-half Zipf: {score.zipf:.2f}  (lower means rarer words)")
    rarer_than_4 = sum(zipf < 4.0 for zipf in report.zipfs) / len(report.zipfs)
    lines.append(f"  share of content words rarer than Zipf 4: {rarer_than_4:.0%}")
    lines.append(
        "  scale: casual ~90, news ~105, analytical ~123. "
        "This list tops out near 140."
    )
    if score.n < 40:
        lines.append("  short sample: a few words can move this number.")
    if short_posts and scored_posts:
        lines.append(
            "  The feed estimate uses every scored word. "
            "The typical-post figure uses posts with at least "
            f"{MIN_CONTENT_WORDS} content words."
        )
    elif short_posts:
        lines.append("  The estimate pools short posts. No single post is long enough to score.")
    if len(scored_posts) >= 2:
        post_iqs = [post.score.iq for post in scored_posts if post.score is not None]
        lines.append(
            f"  typical post: median {fmt_iq(statistics.median(post_iqs))}, "
            f"mean {fmt_iq(statistics.fmean(post_iqs))}"
        )
        if len(post_iqs) >= 5:
            lines.append(
                "  post spread (10th–90th): "
                f"{fmt_iq(percentile(post_iqs, 0.10))}–{fmt_iq(percentile(post_iqs, 0.90))}"
            )
    lines.append("")
    if len(scored_posts) >= 3:
        bands = (
            ("under 85", lambda iq: shown_iq(iq) < 85),
            ("85–99", lambda iq: 85 <= shown_iq(iq) < 100),
            ("100–109", lambda iq: 100 <= shown_iq(iq) < 110),
            ("110–119", lambda iq: 110 <= shown_iq(iq) < 120),
            ("120–129", lambda iq: 120 <= shown_iq(iq) < 130),
            ("130 and up", lambda iq: shown_iq(iq) >= 130),
        )
        counts = [
            sum(1 for post in scored_posts if post.score and predicate(post.score.iq))
            for _, predicate in bands
        ]
        peak = max(counts) if counts else 1
        lines.append("  Post bands")
        for (label, _), count in zip(bands, counts):
            lines.append(f"    {label:<12} {count:>4}  {bar(count, peak)}")
        lines.append("")
    if report.rare_words:
        lines.append("  Rarest scored words")
        lines.append(f"    {'zipf':>5}  {'word':<22} {'count':>5}  {'posts':>5}")
        for word, zipf, count, post_count in report.rare_words:
            lines.append(f"    {zipf:5.2f}  {word:<22} {count:5}  {post_count:5}")
        lines.append("")
    lines.extend(format_post_table(report.posts))
    return "\n".join(lines)


def format_comparison(reports: list[FeedReport]) -> str:
    lines = ["Comparison", f"  {'IQ':>5}  {'median':>6}  {'words':>7}  file"]
    for report in reports:
        iq = fmt_iq(report.score.iq) if report.score else "-"
        scored = [post.score.iq for post in report.posts if post.score is not None]
        median = fmt_iq(statistics.median(scored)) if scored else "-"
        lines.append(
            f"  {iq:>5}  {median:>6}  {len(report.zipfs):7}  {report.label}"
        )
    return "\n".join(lines)


def read_feed(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
        raise SystemExit(f"Could not read {path}: {exc}") from exc


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Estimate an IQ-like score for a social-media feed from word rarity. "
            "Posts in each file are separated by a line of --------."
        )
    )
    parser.add_argument(
        "files",
        nargs="+",
        type=Path,
        help="one text file per media source",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    missing = [path for path in args.files if not path.is_file()]
    if missing:
        for path in missing:
            print(f"Not a file: {path}", file=sys.stderr)
        return 1
    lexicon = load_lexicon(DATA_PATH)
    reports = [
        analyze(lexicon, str(path), read_feed(path))
        for path in args.files
    ]
    chunks = [format_report(report) for report in reports]
    if len(reports) > 1:
        chunks.append(format_comparison(reports))
    print("\n\n".join(chunks))
    return 0 if any(report.score is not None for report in reports) else 1


if __name__ == "__main__":
    raise SystemExit(main())
