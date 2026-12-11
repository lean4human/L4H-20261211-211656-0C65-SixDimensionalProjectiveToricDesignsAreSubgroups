# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The subgroup conjecture for projective toric two-designs in dimension six

## Original statement

    There is no uniformly weighted projective toric $2$-design $X$ in $P(T^6)$ with $|X|=36$ whose point set fails to be an additive subgroup of $P(T^6)$.

## Source or original work

    Joseph T. Iosue, T. C. Mooney, Adam Ehrenberg, Alexey V. Gorshkov. Projective toric designs, quantum state designs, and mutually unbiased bases. Quantum, volume 8, article 1546, 2024. Page fifteen, section four, subsection three, the unnumbered conjecture immediately after Conjecture Four dot Eight. The conjecture is restated in the first paragraph of section five on page sixteen.

## Definitions and assumptions

    Let $T=\mathbb{R}/(2\pi\mathbb{Z})$ with addition, and let $P(T^6)=T^6/T$ be the quotient by the diagonal copy of $T$. Use the unique representative $\varphi=(\varphi_1,\ldots,\varphi_6)$ with $\varphi_1=0$ for each point. A set $X$ of $36$ points, each given weight $1/36$, is a projective toric $2$-design if the following identity holds for all $a,b,c,d\in\{1,\ldots,6\}$, with repeated indices allowed.
    
    $$
    \frac{1}{36}\sum_{\varphi\in X}
    \exp\!\bigl(\mathrm{i}(\varphi_a+\varphi_b-\varphi_c-\varphi_d)\bigr)
    =
    \begin{cases}
    1 & \text{if }\{\!\{a,b\}\!\}=\{\!\{c,d\}\!\},\\
    0 & \text{otherwise}.
    \end{cases}
    $$
    
    The double braces denote multisets. The subgroup condition uses addition in the quotient group.
