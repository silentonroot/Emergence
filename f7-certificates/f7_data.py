"""The seven-party inequality F7: terms, weights, input words and pinned output vectors.

Transcribed from equation (5.1) of A. Hippeläinen, "Holographic entropy inequalities without
unscaled contraction proofs", hexagonmath.org 2611.00252v1. The Lean copy is
`proofs/Emergence/F7Table.lean`. Party O is the purifier and occurs in no printed term.
"""
PARTIES = "ABCDEFGO"

LHS = [
    ("ABC", 2), ("ADE", 2), ("AFG", 2), ("BDF", 1), ("BDG", 4), ("BEF", 4), ("BEG", 1),
    ("CDF", 4), ("CDG", 1), ("CEF", 1), ("ABDF", 2), ("ABEG", 2), ("ACDG", 2),
    ("ACEF", 2), ("BCDE", 1), ("BCFG", 1), ("DEFG", 1), ("BCDEG", 2), ("BCEFG", 2),
    ("CDEFG", 2),
]
RHS = [
    ("B", 3), ("C", 2), ("D", 3), ("E", 2), ("F", 3), ("G", 2), ("AB", 2), ("AD", 2),
    ("AF", 2), ("BE", 3), ("BG", 3), ("CD", 3), ("CF", 3), ("DG", 3), ("EF", 3),
    ("ABDG", 1), ("ABEF", 1), ("ACDF", 1), ("ACEG", 3), ("BCDEF", 1), ("BCDFG", 1),
    ("BDEFG", 1), ("BCDEFG", 4), ("ABCDEFG", 2),
]
ALPHA = [weight for _, weight in LHS]
BETA = [weight for _, weight in RHS]


def word(party: str) -> int:
    """The input word of a party, as an integer. Bit i is set when the party lies in LHS term i."""
    return sum(1 << i for i, (term, _) in enumerate(LHS) if party in term)


def pin(party: str) -> list[int]:
    """The output vector required at `word(party)`, per unit of scale."""
    return [weight if party in term else 0 for term, weight in RHS]
