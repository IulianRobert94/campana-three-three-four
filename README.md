# Explicit height and exponent bounds for the Fermat-Catalan equation

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania · 28 December 2026 · Version 1.0.0

[Zenodo · DOI 10.5281/zenodo.25712146](https://doi.org/10.5281/zenodo.25712146) · [License terms](LICENSE)

[Read the paper](paper/fermat-catalan-bounds.pdf) · [LaTeX source](paper/fermat-catalan-bounds.tex) · [Sources and scope](PRIORITY.md) · [Citation](CITATION.cff)

Let $x,y,z,a,b,c$ be positive integers satisfying

$$
 x^a+y^b=z^c,\qquad \gcd(x,y)=1,\qquad 1/a+1/b+1/c<1.
$$

Then $z^c<2^{29221}$. Every exponent whose base exceeds one is at most 144. In particular $c\le144$ because $z>1$. The unit qualification matters. For example, $1^a+2^3=3^2$ satisfies the hypotheses for every $a\ge7$.

The proof bounds a finite search region for the powered triples. It does not enumerate its solutions. [Earlier work](PRIORITY.md) includes formal finiteness proofs, a previous numerical bound and a preprint reporting the classification into ten triples. The Lean proof here is independent of that classification.

### Proof and checks

* [Campana.fermat_catalan_box](Campana/Fermat.lean) is the explicit bound. The same file proves the finiteness statement FermatCatalanConjecture.fermat_catalan using the definitions from Formal Conjectures.
* The [Campana](Campana) modules establish the height bounds and the remaining multiplicity cases, including squares.
* The [OrderBound](OrderBound) files handle primitive sums of two cube-full integers. This is the same proof as in the companion note. The generator [witnesses.py](witnesses.py) can regenerate the finite certificate list in memory for comparison.

The project folder name reflects an intermediate case. The final theorem is stated for arbitrary positive exponents under the strict reciprocal inequality.

## Reproduction

Use Lean 4.34.1 with the [pinned Lake manifest](lake-manifest.json) and Python 3.10 or later. The first build needs the pinned dependencies. From the project root run the following in a shell with Lake on the path.

~~~
set -e
mkdir -p .check
lake build Campana OrderBound > .check/build.log 2>&1
lake env leanchecker --fresh -v Campana > .check/replay-Campana.log 2>&1
lake env leanchecker --fresh -v OrderBound > .check/replay-OrderBound.log 2>&1
python3 -I witnesses.py > .check/examples.log 2>&1
shasum -a 256 -c verification/files.sha256 > .check/digests.log 2>&1
~~~

[Recorded axiom reports](verification/Lean.txt) · [Kernel replay summary](verification/kernel.txt) · [File digests](verification/files.sha256)

The release records use the declared dependencies. They exclude third-party checkouts, local build caches and machine-specific logs. The checksums cover all distribution files except the checksum list itself.

## Attribution

OpenAI Codex contributed substantially to the mathematical development, proof checking, formalization and writing. This is a preprint. The accompanying checks do not constitute independent peer review. No claim of historical priority is made. See [NOTICE](NOTICE).

## Licensing

The original article and documentation are available under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The original code and formal proofs are available under [Apache 2.0](LICENSES/Apache-2.0.txt). See [LICENSE](LICENSE) and [NOTICE](NOTICE) for scope and credits.
