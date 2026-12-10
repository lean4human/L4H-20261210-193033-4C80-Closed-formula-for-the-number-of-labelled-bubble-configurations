# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Closed formula for the number of labelled bubble configurations on a cycle

## Original statement

    Take the sites to be the elements of $\mathbb Z/L\mathbb Z$ (translations counted separately). A set $B$ of centres is admissible if every clockwise distance $(b-a)\bmod L$ between distinct centres $a\ne b$ is at least five. Each centre is labelled $X$ (energy $+1$) or $Y$ (energy $-1$). Let $D_L(E)$ be the number of pairs (admissible $B$, labelling) of total energy $E$, the empty configuration counted at $E=0$. Put $b_n(E)=\binom n{(n+E)/2}$ if $|E|\le n$ and $n+E$ is even, and $b_n(E)=0$ otherwise. Then for every integer $L\ge5$ and every $E\in\mathbb Z$, $D_L(E)=\mathbf 1_{E=0}+\sum_{n=1}^{\lfloor L/5\rfloor}\frac Ln\binom{L-4n-1}{n-1}b_n(E)$. Moreover, for $1\le n\le\lfloor L/5\rfloor$ the placement coefficient $A_{L,n}=\frac Ln\binom{L-4n-1}{n-1}=\frac L{L-4n}\binom{L-4n}{n}$ is a natural number.

## Source or original work

    The cited manuscript, version 3.

## Definitions and assumptions

    $L\ge5$ an integer (any parity); $E$ any integer.
