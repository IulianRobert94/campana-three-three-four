# Sources and scope

Earlier formalizations of finiteness include [M. V. Prizmic](https://doi.org/10.5281/zenodo.25134529), [F. Chiba](https://doi.org/10.5281/zenodo.25149215) and [S. Høystad](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000149-v1.json). The latter gives a bound in terms of an abc multiplier.

[Y. Yao, Corollary 2.4](https://hexagonmath.org/pdf/2612.01748v1#page=5), gives $z^c<T_4(16745)$ with $T_0(t)=t$ and $T_{i+1}(t)=2^{T_i(t)}$. The bound $2^{29221}$ here is smaller even than $T_2(16745)$ because $29221<2^{16745}$. This comparison concerns those two numerical bounds only.

[K. Zen-U Hotta, Theorem 1.4](https://hexagonmath.org/pdf/2612.02415v1#page=2), reports a complete classification into ten primitive triples up to interchanging the summands. That statement would give a much smaller bound. The present proof does not rely on the classification or verify that manuscript. The contribution documented here is the explicit height and exponent estimates and their Lean proofs.

The [Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FermatCatalanConjecture.lean) are reproduced in Campana/Fermat.lean with their attribution. The demonstration uses the precise positivity, coprimality and strict reciprocal hypotheses. A bound on an exponent attached to the base one would be false.

For the multiplicity problem see [S. Pineda Montoya](https://doi.org/10.5281/zenodo.25349136) and [the discussion of the order 145 case](https://github.com/sapinedamo/weak-campana-sums/blob/d50f65215f30efbd4eb956d07caa806623401999/paper/series/v14/III_Gaps.tex#L3837-L3852). The OrderBound proof here is shared verbatim with the shorter note on cube-full sums.

## Formal dependencies

The pinned dependencies include [EffectiveNeighbours](https://github.com/IulianRobert94/effective-powerful-neighbours/tree/868133edeba0678e58db10ea7e60868099f1eefc) and [Gao's formalization](https://github.com/JonahGao786/consecutive-higher-powerful-integers/tree/4043c44cd9357a55945f36d2ea1b0632eda022e5). See also the [OpenAI work on Beal's conjecture](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026). The mathematical inputs and their formalizations retain their original attribution. Dependency checkouts and compiled caches are excluded from this release.

## Authorship and status

OpenAI Codex contributed substantially to the mathematical development, proof checking, formalization and writing. This is a preprint. The accompanying checks do not constitute independent peer review. No claim of historical priority is made.
