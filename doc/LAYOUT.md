# The layout of the repository

This file is made from the tables of the cut that made this repository, and was brought up
to date for `Extras/`; its numbers are those of the files as they stand here. HOL Light is taken
at commit `c5a0d88b2`.

## 1. The top level

- `README.md`, `LICENSE`, `doc/`.
- `make.ml` loads the forty-six proofs in one session; `check.ml` loads `make.ml` and prints the
  theorems of the top files, the number of hypotheses of each and the axioms of the
  session; `init.ml` does the same while HOL Light starts (the heads of the three files say
  how they are used). HOL Light is started in the root of the repository: it finds a file
  first here and then in its own directory.
- `RH/check.ml`, `ABC/check.ml`, `H10/check.ml`, `Beal/check.ml`, `Extras/check_fermat.ml`,
  `Extras/check_catalan.ml`, `Extras/check_abc_consequences.ml`, `Extras/check_mazur.ml`,
  `Extras/check_von_koch.ml`, `Extras/check_rh_forms.ml`, `Extras/check_abc_consequences_belyi.ml`,
  `Extras/check_szpiro.ml`, `Extras/check_lindelof.ml`, `Extras/check_mertens.ml`,
  `Extras/check_prime_gaps.ml`, `Extras/check_primes_in_progressions.ml`,
  `Extras/check_least_nonresidue.ml`, `Extras/check_miller.ml`, `Extras/check_prime_ideal.ml`,
  `Extras/check_lindelof_lfunctions.ml`, `Extras/check_quadratic_field_primes.ml`,
  `Extras/check_consecutive_fourfull.ml`, `Extras/check_kummer_fields.ml`, `Extras/check_artin.ml`,
  `Extras/check_prime_ideals_short.ml`, `Extras/check_least_primitive_root.ml`,
  `Extras/check_zero_counting.ml`, `Extras/check_franel_landau.ml`,
  `Extras/check_lfunction_zeros.ml`, `Extras/check_landau_gronwall.ml`, `Extras/check_riesz.ml`,
  `Extras/check_squarefree.ml`, `Extras/check_littlewood.ml`, `Extras/check_abc_powers.ml`,
  `Extras/check_littlewood_critical.ml`, `Extras/check_zero_gaps.ml`, `Extras/check_cramer.ml`,
  `Extras/check_hasse.ml`, `Extras/check_piltz.ml`, `Extras/check_landau.ml`,
  `Extras/check_explicit_formula.ml`, `Extras/check_mason_stothers.ml`,
  `Extras/check_littlewood_lfunctions.ml`, `Extras/check_selberg.ml`,
  `Extras/check_li_criterion.ml`, `Extras/check_nicolas.ml`: each loads one of the proofs alone and
  prints its theorems in the same way.
- `H10/check_undecidability.ml` loads an optional part, which `make.ml` and `check.ml` leave out: Hilbert's tenth problem over the rationals: the link to logic.
- `holtrace/`: the re-check of forty-six of the loads with HOLTrace: scripts, their README and
  the results of our runs. No load reads it, and the tables below do not count its files.

## 2. The directories

| directory | files | lines | cut down | loaded by | what it holds |
|---|---:|---:|---:|---|---|
| `Tensor/` | 284 | 173,541 | 163 | RH ABC H10 Beal Fermat Catalan Consequences Mazur Koch Forms Belyi Szpiro Lindelof Mertens Gaps Progressions Nonresidue Miller Ideals Lfunctions Quadratic Fourfull Artin Short Proot Zeros Farey Lzeros Riesz Squarefree Littlewood Powers Critical ZeroGaps Cramer Hasse Piltz Landau Explicit Lcritical Selberg Li Nicolas | the common foundation of the proofs of the Riemann hypothesis, of abc and of Beal's conjecture: arithmetic tensor geometry (layouts of tensors, prices, the places of number fields, the product formula for tensors) |
| `RH/` | 685 | 216,737 | 209 | RH Koch Forms Lindelof Mertens Gaps Progressions Nonresidue Miller Ideals Lfunctions Quadratic Artin Short Proot Zeros Farey Lzeros Riesz Squarefree Littlewood Critical ZeroGaps Cramer Hasse Piltz Landau Explicit Lcritical Selberg Li Nicolas | the Riemann hypothesis, the extended Riemann hypothesis for number fields and the forms of the generalized Riemann hypothesis. The top files are `RH/riemann_hypothesis.ml`, `RH/extended_riemann_hypothesis.ml` and six files `RH/grh_*.ml` |
| `ABC/` | 248 | 80,207 | 80 | ABC H10 Consequences Mazur Belyi Szpiro Powers | the abc conjecture, and the consequences of it that the proof in `H10/` uses. The top file is `ABC/abc_conjecture.ml` |
| `Beal/` | 774 | 444,077 | 335 | Beal Fermat Catalan Fourfull | Beal's conjecture, with Fermat's Last Theorem as a corollary. The top file is `Beal/beal_conjecture.ml` |
| `Extras/` | 140 | 118,865 | 0 | Fermat Catalan Consequences Mazur Koch Forms Belyi Szpiro Lindelof Mertens Gaps Progressions Nonresidue Miller Ideals Lfunctions Quadratic Fourfull Kummer Artin Short Proot Zeros Farey Lzeros Gronwall Riesz Squarefree Littlewood Powers Critical ZeroGaps Cramer Hasse Piltz Landau Explicit Mason Lcritical Selberg Li Nicolas | further results proved on the same machinery: Fermat's Last Theorem without the searches, Catalan's conjecture, that no two consecutive numbers are both 4-full, twenty consequences of the abc conjecture (without bounds), that Mazur's conjecture on the topology of rational points is false, von Koch's theorem (the prime number theorem with the error term of the Riemann hypothesis) with Mertens's theorems, two classical forms of the Riemann hypothesis, Roth's theorem and Mordell's conjecture for hyperelliptic curves from the abc conjecture (without bounds), Szpiro's conjecture for elliptic curves over Q from the abc conjecture (without a bound), with Tate's algorithm and the conductor, and three more consequences of the Riemann hypothesis: the Lindelof hypothesis, the bounds for the Mertens function and for the Liouville function with the series of the Moebius function, and Cramer's theorem on the gaps between primes, and three consequences of the generalized Riemann hypothesis for Dirichlet L-functions, uniform in the modulus: primes in arithmetic progressions with the error term of the hypothesis, the least quadratic non-residue (Ankeny's theorem), and Miller's primality test, and three more consequences of the extended and the generalized Riemann hypothesis: the prime ideal theorem with the error term of the hypothesis, uniform in the field, Dirichlet L-functions to the right of the critical line, and the least prime with a given quadratic character, with the least prime that splits and the least that is inert in a quadratic field, and three more on the extended Riemann hypothesis: the theorem of Frobenius with the same error term, prime ideals of degree one in short intervals, and Artin's conjecture on primitive roots for every base (after Hooley), with the Kummer fields Q(zeta_k, a^(1/k)) and their degrees, which stand on HOL Light's library alone, and two more: the least primitive root of a prime, a consequence of the generalized Riemann hypothesis for Dirichlet L-functions, and the Riemann-von Mangoldt formula for the number of the zeros of the zeta function, and three more on the Riemann hypothesis: the determinant of Redheffer's matrix, which is the Mertens function, Mertens's third theorem with Euler's constant, and the theorem of Franel and Landau on the Farey fractions, and one more on the generalized Riemann hypothesis for Dirichlet L-functions: the count of the zeros of the L-function of a primitive character, the Riemann-von Mangoldt formula for Dirichlet L-functions, and two theorems that need no hypothesis and stand on HOL Light's library alone, with Mertens's third theorem, on which they rest: the theorems of Landau and of Gronwall on the extreme orders of Euler's function and of the sum of the divisors, and five more: on the Riemann hypothesis the series of Riesz and of Hardy and Littlewood, the count of the squarefree numbers with the exponent 2/5, and the zeros of zeta in short intervals with the n-th zero; on the Riemann hypothesis and its generalized form Littlewood's bounds on the line 1, with the sums of a character; and on the abc conjecture the powerful values of polynomials, with the conjecture of Schinzel and Tijdeman, and the prime factors of 2^n - 1; and with the count of the zeros of Dirichlet L-functions their zeros in short intervals; and on the Riemann hypothesis Littlewood's theorems of 1924: his bounds near the critical line, with the Mertens function, and the zeros counted with his remainder, with their gaps; and on the Riemann hypothesis the order of zeta in the critical strip with its moments, the primes in short intervals, the numbers of Maslanka, Cramer's mean value theorem and the divisor problem of Piltz, with Dirichlet's theorem on the number of the divisors, which needs no hypothesis; and Hasse's densities, with the count and the error term of the extended Riemann hypothesis and with the degrees of the Kummer fields of prime power index; and on the Riemann hypothesis Landau's formula, the explicit formula of von Mangoldt with a sharp cut, Selberg's theorem on primes in almost all short intervals, and the partial fractions and Hadamard's product for Riemann's function xi, with Li's criterion in the direction from the hypothesis; on its generalized form Littlewood's bounds and counts for Dirichlet L-functions; on the abc conjecture Granville's theorem on the squarefree values of polynomials; and, without a hypothesis and from HOL Light's library alone, the theorem of Mason and Stothers with Fermat's last theorem for polynomials; and on the Riemann hypothesis the gaps between primes after Selberg, the limit in Cramer's mean value theorem with Schmidt's theorem, and Nicolas's inequality for the products of the first primes; on the abc conjecture the squarefree numbers in short intervals; and, from HOL Light's library alone, the derivative of the zeta function at 0. The top files are `Extras/beal_fermat_direct.ml`, `Extras/catalan_conjecture.ml`, `Extras/abc_consequences.ml`, `Extras/mazur_conjecture.ml`, `Extras/von_koch.ml`, `Extras/riemann_hypothesis_forms.ml`, `Extras/abc_consequences_belyi.ml`, `Extras/abc_app_szpiro.ml`, `Extras/lindelof_hypothesis.ml`, `Extras/mobius_series.ml`, `Extras/prime_gaps.ml`, `Extras/least_prime_in_progression.ml`, `Extras/least_nonresidue.ml`, `Extras/miller_test.ml`, `Extras/consecutive_fourfull.ml`, `Extras/least_prime_ideal.ml`, `Extras/mobius_character_sums.ml`, `Extras/quadratic_field_primes.ml`, `Extras/mertens_theorems.ml`, `Extras/liouville_function.ml`, `Extras/kummer_discriminant.ml`, `Extras/artin_primitive_roots.ml`, `Extras/prime_ideals_short.ml`, `Extras/frobenius_erh.ml`, `Extras/least_primitive_root.ml`, `Extras/zero_counting.ml`, `Extras/kummer_degree.ml`, `Extras/artin_conjecture.ml`, `Extras/redheffer_matrix.ml`, `Extras/mertens_constant.ml`, `Extras/franel_landau.ml`, `Extras/lfunction_zero_counting.ml`, `Extras/mertens_third.ml`, `Extras/landau_gronwall.ml`, `Extras/riesz_criterion.ml`, `Extras/squarefree_count.ml`, `Extras/zero_ordinates.ml`, `Extras/littlewood_lfunctions.ml`, `Extras/character_sums.ml`, `Extras/abc_app_powerful_values.ml`, `Extras/abc_app_mersenne.ml`, `Extras/lfunction_zero_ordinates.ml`, `Extras/littlewood_critical_line.ml`, `Extras/mertens_littlewood.ml`, `Extras/zero_counting_littlewood.ml`, `Extras/zero_gaps.ml`, `Extras/zeta_strip_order.ml`, `Extras/primes_short_intervals.ml`, `Extras/baez_duarte.ml`, `Extras/cramer_mean_value.ml`, `Extras/kummer_prime_power.ml`, `Extras/hasse_density.ml`, `Extras/piltz_divisor_problem.ml`, `Extras/dirichlet_divisor_problem.ml`, `Extras/landau_formula.ml`, `Extras/explicit_formula.ml`, `Extras/mason_stothers.ml`, `Extras/littlewood_critical_lfunctions.ml`, `Extras/lfunction_zero_gaps.ml`, `Extras/selberg_mean_square.ml`, `Extras/primes_almost_all_intervals.ml`, `Extras/li_criterion.ml`, `Extras/xi_hadamard_product.ml`, `Extras/zeta_zeros_inverse_squares.ml`, `Extras/abc_app_squarefree_values.ml`, `Extras/prime_gaps_squares.ml`, `Extras/zeta_at_zero.ml`, `Extras/cramer_mean_limit.ml`, `Extras/schmidt_oscillation.ml`, `Extras/nicolas_criterion.ml` and `Extras/abc_app_squarefree_gaps.ml` |
| `H10/` | 27 | 11,686 | 12 | H10 Mazur | the integers are a Diophantine subset of the rationals. The top file is `H10/hilbert_tenth_over_q.ml`; `H10/undecidability.ml` is the top file of the optional link to logic |
| `Congruent/` | 56 | 35,882 | 25 | H10 Mazur | the criterion for congruent numbers that the proof in `H10/` uses |
| `FLT/` | 249 | 177,929 | 230 | RH ABC H10 Beal Fermat Catalan Consequences Mazur Koch Forms Belyi Szpiro Lindelof Mertens Gaps Progressions Nonresidue Miller Ideals Lfunctions Quadratic Fourfull Artin Short Proot Zeros Farey Lzeros Riesz Squarefree Littlewood Powers Critical ZeroGaps Cramer Hasse Piltz Landau Explicit Lcritical Selberg Li Nicolas | number theory from the proof of Fermat's Last Theorem in HOL Light (adeles and ideles, Hecke characters, class field theory, Witt vectors and more), cut down to what the proofs here use |
| `ANT/` | 20 | 14,300 | 13 | RH ABC H10 Beal Fermat Catalan Consequences Mazur Koch Forms Belyi Szpiro Lindelof Mertens Gaps Progressions Nonresidue Miller Ideals Lfunctions Quadratic Fourfull Artin Short Proot Zeros Farey Lzeros Riesz Squarefree Littlewood Powers Critical ZeroGaps Cramer Hasse Piltz Landau Explicit Lcritical Selberg Li Nicolas | algebraic number theory that HOL Light's `ANT/` does not have (the field of algebraic numbers, local fields and local reciprocity, quadratic fields and the genera of quadratic forms, Picard groups, discrete subgroups), at the paths that the files would have in HOL Light, cut down in the same way |
| `Algebra/` | 2 | 4,305 | 2 | RH Progressions Nonresidue Miller Ideals Lfunctions Quadratic Artin Short Proot Lzeros Littlewood Hasse Lcritical | the cohomology of Galois groups and the theorem of Tate and Nakayama: two files beside HOL Light's `Algebra/`, cut down in the same way |
| `Baker/` | 6 | 3,658 | 4 | H10 Mazur | the theorem of Schneider and Lang and its use for elliptic functions of the third kind: files beside HOL Light's `Baker/` |
| `Elliptic/` | 114 | 79,217 | 101 | H10 Mazur Szpiro | elliptic curves, Diophantine sets, Hilbert's tenth problem over the integers and the theory under the criterion for congruent numbers, cut down in the same way |
| `Library/` | 7 | 3,260 | 6 | RH ABC H10 Beal Fermat Catalan Consequences Mazur Koch Forms Belyi Szpiro Lindelof Mertens Gaps Progressions Nonresidue Miller Ideals Lfunctions Quadratic Fourfull Artin Short Proot Zeros Farey Lzeros Riesz Squarefree Littlewood Powers Critical ZeroGaps Cramer Hasse Piltz Landau Explicit Lcritical Selberg Li Nicolas | matrices over a commutative ring, the modular group and a count of the zeros of polynomials: files beside HOL Light's `Library/`, cut down in the same way |
| `Modular/` | 84 | 50,406 | 56 | RH H10 Mazur Progressions Nonresidue Miller Ideals Lfunctions Quadratic Artin Short Proot Lzeros Littlewood Hasse Lcritical | modular forms and theta functions, cut down in the same way |
| `Multivariate/` | 7 | 1,730 | 6 | RH H10 Beal Fermat Catalan Mazur Progressions Nonresidue Miller Ideals Lfunctions Quadratic Fourfull Artin Short Proot Lzeros Littlewood Hasse Lcritical | sums of Gaussians, the characters of finite cyclic groups, Euler factors and matrices indexed by sets: files beside HOL Light's `Multivariate/`, cut down in the same way |
| `Sieve/` | 3 | 909 | 2 | RH ABC H10 Beal Fermat Catalan Consequences Mazur Koch Forms Belyi Szpiro Lindelof Mertens Gaps Progressions Nonresidue Miller Ideals Lfunctions Quadratic Fourfull Artin Short Proot Zeros Farey Lzeros Riesz Squarefree Littlewood Powers Critical ZeroGaps Cramer Hasse Piltz Landau Explicit Lcritical Selberg Li Nicolas | Dirichlet L-functions on the whole plane, the theorem of Green and Tao in a residue class and a lemma on logarithmic derivatives: files beside HOL Light's `Sieve/` |
| all | 2,706 | 1,416,709 | 1,244 | | |

"Lines" are the lines of the files as they stand here, comments and blank lines included.
"Cut down" are the files from which definitions and theorems were taken out because no
theorem that the check files then printed depended on them (section 5). "Loaded by" names the
loads of section 3. The data file of `Beal/` is counted as a file.

The repository holds only the files that HOL Light itself lacks: the forty-six loads read
312 more files from HOL Light's own library.

## 3. The loads

| load | top files, in the order of loading | theorems that the check file prints: of each top file |
|---|---|---|
| `RH/check.ml` | `RH/riemann_hypothesis.ml`<br>`RH/extended_riemann_hypothesis.ml`<br>`RH/grh_main.ml`<br>`RH/grh_lfun.ml`<br>`RH/grh_strong_erh.ml`<br>`RH/grh_sharp_zero.ml`<br>`RH/grh_hecke_rat.ml`<br>`RH/grh_abelian.ml` | 2<br>3<br>5<br>12<br>5<br>12<br>15<br>13 |
| `ABC/check.ml` | `ABC/abc_conjecture.ml` | 6 |
| `H10/check.ml` | `H10/hilbert_tenth_over_q.ml` | 6 and, below it, `H10_HEIGHT_BOUND` `GREEN_TAO_CLASS_17_MOD_56` `CONGRUENT_TWIST_POINTS` `TYZ7_GENUS_CRITERION` `ABC_RATIONAL_REDUCTION` |
| `Beal/check.ml` | `Beal/beal_conjecture.ml` | 1 and, below it, `BEAL_FERMAT` `BEAL_SPECTRAL_INEQUALITY` |
| `Extras/check_fermat.ml` | `Extras/beal_fermat_direct.ml` | 1 |
| `Extras/check_catalan.ml` | `Extras/catalan_conjecture.ml` | 2 |
| `Extras/check_abc_consequences.ml` | `Extras/abc_consequences.ml` | 20 (of the thirteen files of `Extras/` that it loads) |
| `Extras/check_mazur.ml` | `Extras/mazur_conjecture.ml` | 2 |
| `Extras/check_von_koch.ml` | `Extras/von_koch.ml`<br>`Extras/mertens_theorems.ml`<br>`Extras/mertens_constant.ml` | 4 (one of them of `Extras/von_koch_contour.ml`, which it loads)<br>4 (one of them of `Extras/mertens_third.ml`, which it loads)<br>2 |
| `Extras/check_rh_forms.ml` | `Extras/riemann_hypothesis_forms.ml` | 5 |
| `Extras/check_abc_consequences_belyi.ml` | `Extras/abc_consequences_belyi.ml` | 4 (of the three files of `Extras/` that it loads) |
| `Extras/check_szpiro.ml` | `Extras/abc_app_szpiro.ml` | 2 (and, by this check file alone, 16 definitions under their statements) |
| `Extras/check_lindelof.ml` | `Extras/lindelof_hypothesis.ml` | 5 (two of them of `Extras/zeta_halfplane.ml`, which it loads) |
| `Extras/check_mertens.ml` | `Extras/mobius_series.ml`<br>`Extras/liouville_function.ml`<br>`Extras/redheffer_matrix.ml` | 5 (one of them of `Extras/mertens_function.ml`, which it loads)<br>2<br>2 |
| `Extras/check_prime_gaps.ml` | `Extras/prime_gaps.ml`<br>`Extras/primes_short_intervals.ml` | 3<br>2 |
| `Extras/check_primes_in_progressions.ml` | `Extras/least_prime_in_progression.ml` | 5 (one of them of `Extras/grh_character_sums.ml` and three of `Extras/primes_in_progressions.ml`, which it loads) |
| `Extras/check_least_nonresidue.ml` | `Extras/least_nonresidue.ml` | 2 |
| `Extras/check_miller.ml` | `Extras/miller_test.ml` | 4 |
| `Extras/check_prime_ideal.ml` | `Extras/least_prime_ideal.ml`<br>`Extras/frobenius_erh.ml` | 7 (four of them of `Extras/prime_ideal_theorem.ml`, which it loads)<br>2 |
| `Extras/check_lindelof_lfunctions.ml` | `Extras/mobius_character_sums.ml` | 8 (six of them of `Extras/lindelof_lfunctions.ml`, which it loads) |
| `Extras/check_quadratic_field_primes.ml` | `Extras/quadratic_field_primes.ml` | 8 (four of them of `Extras/least_prime_residue.ml`, which it loads) |
| `Extras/check_consecutive_fourfull.ml` | `Extras/consecutive_fourfull.ml` | 2 |
| `Extras/check_kummer_fields.ml` | `Extras/kummer_discriminant.ml`<br>`Extras/kummer_degree.ml`<br>`Extras/kummer_prime_power.ml` | 5 (four of them of `Extras/kummer_fields.ml`, which it loads)<br>2<br>4 |
| `Extras/check_artin.ml` | `Extras/artin_conjecture.ml` | 10 (three of them of `Extras/artin_primitive_roots.ml` and two of `Extras/kummer_split_primes.ml`, which it loads) |
| `Extras/check_prime_ideals_short.ml` | `Extras/prime_ideals_short.ml` | 6 |
| `Extras/check_least_primitive_root.ml` | `Extras/least_primitive_root.ml` | 3 |
| `Extras/check_zero_counting.ml` | `Extras/zero_counting.ml`<br>`Extras/zero_ordinates.ml` | 2<br>5 |
| `Extras/check_franel_landau.ml` | `Extras/franel_landau.ml` | 4 (one of them of `Extras/farey_sums.ml`, which it loads) |
| `Extras/check_lfunction_zeros.ml` | `Extras/lfunction_zero_counting.ml`<br>`Extras/lfunction_zero_ordinates.ml` | 2<br>2 |
| `Extras/check_landau_gronwall.ml` | `Extras/mertens_third.ml`<br>`Extras/landau_gronwall.ml` | 1<br>2 |
| `Extras/check_riesz.ml` | `Extras/riesz_criterion.ml`<br>`Extras/baez_duarte.ml` | 4 (two of them of `Extras/riesz_series.ml`, which it loads)<br>2 |
| `Extras/check_squarefree.ml` | `Extras/squarefree_count.ml` | 5 (three of them of `Extras/kfree_numbers.ml`, which it loads) |
| `Extras/check_littlewood.ml` | `Extras/littlewood_lfunctions.ml`<br>`Extras/character_sums.ml` | 5 (two of them of `Extras/littlewood_line_one.ml`, which it loads)<br>1 |
| `Extras/check_abc_powers.ml` | `Extras/abc_app_powerful_values.ml`<br>`Extras/abc_app_mersenne.ml`<br>`Extras/abc_app_squarefree_values.ml`<br>`Extras/abc_app_squarefree_gaps.ml` | 4<br>1<br>5 (one of them of `Extras/squarefree_values_sieve.ml`, which it loads)<br>1 |
| `Extras/check_littlewood_critical.ml` | `Extras/littlewood_critical_line.ml`<br>`Extras/mertens_littlewood.ml`<br>`Extras/zeta_strip_order.ml` | 4<br>2<br>4 |
| `Extras/check_zero_gaps.ml` | `Extras/zero_counting_littlewood.ml`<br>`Extras/zero_gaps.ml` | 2<br>3 |
| `Extras/check_cramer.ml` | `Extras/cramer_mean_value.ml`<br>`Extras/cramer_mean_limit.ml`<br>`Extras/schmidt_oscillation.ml` | 1<br>1<br>1 |
| `Extras/check_hasse.ml` | `Extras/hasse_density.ml` | 4 |
| `Extras/check_piltz.ml` | `Extras/piltz_divisor_problem.ml`<br>`Extras/dirichlet_divisor_problem.ml` | 1<br>1 |
| `Extras/check_landau.ml` | `Extras/landau_formula.ml` | 3 |
| `Extras/check_explicit_formula.ml` | `Extras/explicit_formula.ml` | 1 |
| `Extras/check_mason_stothers.ml` | `Extras/mason_stothers.ml` | 2 |
| `Extras/check_littlewood_lfunctions.ml` | `Extras/littlewood_critical_lfunctions.ml`<br>`Extras/lfunction_zero_gaps.ml` | 4<br>5 |
| `Extras/check_selberg.ml` | `Extras/selberg_mean_square.ml`<br>`Extras/primes_almost_all_intervals.ml`<br>`Extras/prime_gaps_squares.ml` | 1<br>3<br>3 |
| `Extras/check_li_criterion.ml` | `Extras/li_criterion.ml`<br>`Extras/xi_hadamard_product.ml`<br>`Extras/zeta_zeros_inverse_squares.ml`<br>`Extras/zeta_at_zero.ml` | 4 (one of them of `Extras/xi_partial_fractions.ml`, which it loads)<br>1<br>3<br>1 |
| `Extras/check_nicolas.ml` | `Extras/nicolas_criterion.ml` | 2 |
| `H10/check_undecidability.ml` (optional) | `H10/hilbert_tenth_over_q.ml`<br>`H10/undecidability.ml` | 3 (of `H10/undecidability.ml`) |

`make.ml` loads the first top file of each of the first eighteen rows in this order, with
`Extras/consecutive_fourfull.ml` behind `Extras/catalan_conjecture.ml`, and then
`Extras/least_prime_ideal.ml`, `Extras/mobius_character_sums.ml`,
`Extras/quadratic_field_primes.ml`, `Extras/mertens_theorems.ml`, `Extras/liouville_function.ml`,
`Extras/artin_primitive_roots.ml`, `Extras/prime_ideals_short.ml`, `Extras/frobenius_erh.ml`,
`Extras/least_primitive_root.ml`, `Extras/zero_counting.ml`, `Extras/artin_conjecture.ml`,
`Extras/redheffer_matrix.ml`, `Extras/mertens_constant.ml`, `Extras/franel_landau.ml`,
`Extras/lfunction_zero_counting.ml`, `Extras/landau_gronwall.ml`, `Extras/riesz_criterion.ml`,
`Extras/squarefree_count.ml`, `Extras/zero_ordinates.ml`, `Extras/littlewood_lfunctions.ml`,
`Extras/character_sums.ml`, `Extras/abc_app_powerful_values.ml`, `Extras/abc_app_mersenne.ml`,
`Extras/lfunction_zero_ordinates.ml`, `Extras/mertens_littlewood.ml`, `Extras/zero_gaps.ml`,
`Extras/zeta_strip_order.ml`, `Extras/primes_short_intervals.ml`, `Extras/baez_duarte.ml`,
`Extras/cramer_mean_value.ml`, `Extras/hasse_density.ml`, `Extras/piltz_divisor_problem.ml`,
`Extras/dirichlet_divisor_problem.ml`, `Extras/landau_formula.ml`, `Extras/explicit_formula.ml`,
`Extras/mason_stothers.ml`, `Extras/littlewood_critical_lfunctions.ml`,
`Extras/lfunction_zero_gaps.ml`, `Extras/primes_almost_all_intervals.ml`,
`Extras/li_criterion.ml`, `Extras/xi_hadamard_product.ml`, `Extras/zeta_zeros_inverse_squares.ml`,
`Extras/abc_app_squarefree_values.ml`, `Extras/prime_gaps_squares.ml`,
`Extras/schmidt_oscillation.ml`, `Extras/nicolas_criterion.ml` and
`Extras/abc_app_squarefree_gaps.ml`; it has no line for `Extras/least_nonresidue.ml`, which
`Extras/miller_test.ml` loads, none for `Extras/kummer_discriminant.ml` and
`Extras/kummer_degree.ml`, which the load of `Extras/artin_primitive_roots.ml` reads, none for
`Extras/mertens_third.ml`, which `Extras/mertens_theorems.ml` loads, none for
`Extras/littlewood_critical_line.ml` and `Extras/zero_counting_littlewood.ml`, which
`Extras/mertens_littlewood.ml` and `Extras/zero_gaps.ml` load, none for
`Extras/kummer_prime_power.ml`, which `Extras/hasse_density.ml` loads, none for
`Extras/selberg_mean_square.ml`, which `Extras/primes_almost_all_intervals.ml` loads, none for
`Extras/cramer_mean_limit.ml`, which `Extras/schmidt_oscillation.ml` loads, and none for
`Extras/zeta_at_zero.ml`, which the load of `Extras/li_criterion.ml` reads. A file that an earlier
top file has loaded is not loaded again. A check file prints every theorem that its top files
themselves prove, and with them the theorems named in the last column, which stand in files below
the top files.
Of `Extras/beal_fermat_direct.ml`, `Extras/catalan_conjecture.ml`, `Extras/mazur_conjecture.ml`
and `H10/undecidability.ml` it prints the theorems that the file names as its results
(`BEAL_FERMAT_DIRECT`; `CATALAN_CONJECTURE`, `CATALAN_CONJECTURE_INT`; `MAZUR_CONJECTURE_FALSE`,
`MAZUR_INTEGERS_POLYNOMIAL`; `H10Q_REDUCTION`, `H10Q_NOT_SIGMA1`, `H10Q_NOT_DELTA1`), not the
lemmas beside them. `Extras/abc_consequences.ml` proves nothing itself: it loads the proof of the
abc conjecture and thirteen files of consequences, and the check files print the twenty theorems
that its head lists, among those of the top files.
Of `Extras/von_koch.ml` they print the four statements with which its head begins, among those of
the top files as well: three are its own, and `VON_KOCH_PSI` stands in
`Extras/von_koch_contour.ml`. Of `Extras/riemann_hypothesis_forms.ml` they print five theorems:
the two forms, `RH_XI_REAL_ROOTS`, and the lemmas `RH_XI_EQ_0` and `RH_ALTERNATING_SERIES_ZETA`.
`Extras/abc_consequences_belyi.ml` proves nothing itself either: it loads the proof of the abc
conjecture and three files of `Extras/`, and the check files print the four theorems that its head
lists first, among those of the top files.
Of `Extras/abc_app_szpiro.ml` they print the two theorems that its head names (`ABC_APP_SZPIRO`,
`ABC_APP_SZPIRO_SEMISTABLE`), not the lemmas beside them; `Extras/check_szpiro.ml` prints after
them 16 definitions of `Extras/tate_algorithm.ml` and of three files `Extras/tate_restored_*.ml`,
on which the two statements stand.
Of `Extras/lindelof_hypothesis.ml` they print the three statements with which its head begins and,
among those of the top files as well, the two theorems of `Extras/zeta_halfplane.ml`
(`RH_ZETA_HALFPLANE_BOUND`, `RH_INV_ZETA_HALFPLANE_BOUND`). Of `Extras/mobius_series.ml` they
print the four statements with which its head begins and, in the same way,
`MERTENS_FUNCTION_BOUND` of `Extras/mertens_function.ml`. Of `Extras/prime_gaps.ml` they print
`CRAMER_PRIME_GAP`, `CRAMER_CONSECUTIVE_PRIMES` and `PRIMES_BETWEEN_CUBES`, not the lemmas beside
them.
Of `Extras/least_prime_in_progression.ml` they print `GRH_LEAST_PRIME_PROGRESSION` and, among
those of the top files as well, `GRH_PSI_CHARACTER` of `Extras/grh_character_sums.ml` and the
three statements with which the head of `Extras/primes_in_progressions.ml` begins. Of
`Extras/least_nonresidue.ml` they print the two statements with which its head begins, and of
`Extras/miller_test.ml` the four statements with which its head begins, not the lemmas beside
them.
Of `Extras/mertens_theorems.ml` they print the three statements with which its head begins, and of
`Extras/liouville_function.ml` the two with which its head begins. Of
`Extras/least_prime_ideal.ml` they print the three statements with which its head begins and,
among those of the top files as well, four of the six of the head of
`Extras/prime_ideal_theorem.ml` (`PRIME_IDEAL_THEOREM`, `PRIME_IDEAL_THEOREM_PSI`,
`PRIME_IDEAL_THEOREM_THETA`, `PRIME_IDEAL_THEOREM_FIELD`). Of `Extras/mobius_character_sums.ml`
they print the two statements with which its head begins and, in the same way, the six of the head
of `Extras/lindelof_lfunctions.ml`; of `Extras/quadratic_field_primes.ml` the four statements with
which its head begins and the four of the head of `Extras/least_prime_residue.ml`; and of
`Extras/consecutive_fourfull.ml` the two statements with which its head begins, not the lemmas
beside them. Of `Extras/frobenius_erh.ml` they print the two statements with which its head
begins. Of `Extras/kummer_discriminant.ml` they print the first statement of its head and, among
those of the top files as well, four of the five of the head of `Extras/kummer_fields.ml` (not
`KUMMER_COMPLEX_FIELD`, whose case a = 2 is `KUMMER_2_COMPLEX`); of `Extras/kummer_degree.ml` the
first two statements of its head; of `Extras/artin_conjecture.ml` the five statements with which
its head begins and, in the same way, the first three of the head of
`Extras/artin_primitive_roots.ml`, the theorems for the number 2, and the second and the third of
the head of `Extras/kummer_split_primes.ml` (`KUMMER_SPLIT_COUNT`, `KUMMER_2_SPLIT_COUNT`; the
first, the general count `KUMMER_SPLIT_COUNT_FIELD`, is not printed); and of
`Extras/prime_ideals_short.ml` the six statements with which its head begins, not the lemmas
beside them. No theorem of `Extras/hooley_sieve.ml`, of `Extras/ramified_primes.ml` or of
`Extras/von_koch_smooth.ml` is printed: the last has general theorems with a hypothesis on the
zeros of a function, which are lemmas here. Of `Extras/least_primitive_root.ml` they print the
three statements with which its head begins, and of `Extras/zero_counting.ml` the two with which
its head begins, not the general theorem `RVM_COUNT_GENERAL`, which its head states as well, nor
the lemmas beside them. No theorem of `Extras/power_residue_sums.ml` or of
`Extras/gamma_argument.ml` is printed, and `GCS_CESARO_CHARACTERS` of
`Extras/grh_character_sums.ml` is not: they are lemmas. No theorem of `Extras/artin_density.ml` is
printed, and the sieve for a base a of `Extras/artin_primitive_roots.ml` (`ARTIN_HOOLEY_SIEVE`,
with hypotheses on a main-term function) is not: they are lemmas. Of `Extras/redheffer_matrix.ml`
they print the two statements with which its head begins, not the two other forms of the identity
(`REDHEFFER_DETERMINANT_INT`, `REDHEFFER_DETERMINANT_MATRIX`); of `Extras/mertens_constant.ml` the
two statements with which its head begins; and of `Extras/franel_landau.ml` the three statements
with which its head begins and, among those of the top files as well, the first statement of the
head of `Extras/farey_sums.ml` (`FAREY_COS_SUM`). No theorem of `Extras/sawtooth_integral.ml` is
printed, and the other theorems of `Extras/farey_sums.ml` are not: they are lemmas here. Of
`Extras/lfunction_zero_counting.ml` they print the two statements with which its head begins, not
the upper bound `GRH_LFUNCTION_ZERO_UPPER`, which its head states as well, nor the lemmas beside
them. Of `Extras/mertens_third.ml` they print the first statement of its head (`MERTENS_THIRD`),
not `MERTENS_PRODUCT_LOG_EULER`, which its head states as well, nor the lemmas beside them; and of
`Extras/landau_gronwall.ml` the two statements with which its head begins, not the lemmas beside
them. Of `Extras/zero_ordinates.ml` they print the five statements with which its head begins; of
`Extras/riesz_criterion.ml` the two statements with which its head begins and, among those of the
top files as well, the two of the head of `Extras/riesz_series.ml`; of
`Extras/squarefree_count.ml` the two statements with which its head begins and, in the same way,
three of the four of the head of `Extras/kfree_numbers.ml` (not `KFREE_COUNT_MOBIUS`); of
`Extras/littlewood_lfunctions.ml` the three statements with which its head begins and, in the same
way, the first two of the head of `Extras/littlewood_line_one.ml`, not the two general theorems
`LW_LOGDERIV_GENERAL` and `LW_LINE_ONE_GENERAL`, which that head states as well; of
`Extras/character_sums.ml` the statement of its head; of `Extras/abc_app_powerful_values.ml` the
two statements with which its head begins and the two for the polynomials without multiple root,
which its head names behind them (`ABC_APP_POWERFUL_VALUES`, `ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE`);
and of `Extras/abc_app_mersenne.ml` the first statement of its head, not the two lemmas
`MERSENNE_ORDER_CLASS` and `MERSENNE_SMALL_PRIMES`, which its head states as well. No theorem of
`Extras/littlewood_cesaro.ml` or of `Extras/littlewood_summation.ml` is printed: they are lemmas
here. Of `Extras/lfunction_zero_ordinates.ml` they print the two statements with which its head
begins, not the two lemmas beside them. Of `Extras/littlewood_critical_line.ml` they print the
four statements with which its head begins, not the four general lemmas `LWC_LOGDERIV_NEAR_LINE`,
`LWC_LOG_SEGMENT`, `LWC_MODULUS_NEAR_LINE` and `LWC_CRITICAL_LINE_GENERAL`, which its head states
as well; of `Extras/mertens_littlewood.ml` the two statements with which its head begins, not the
lemma `LWM_INV_ZETA_XI_BOUND`, which its head states as well; of
`Extras/zero_counting_littlewood.ml` the two statements with which its head begins, not the
general theorem `RVM_COUNT_LITTLEWOOD_GENERAL`, which its head states as well; and of
`Extras/zero_gaps.ml` the three statements with which its head begins. No theorem of
`Extras/littlewood_pole_kernel.ml` or of `Extras/littlewood_selberg.ml` is printed: they are
lemmas here. Of `Extras/zeta_strip_order.ml` they print the four statements with which its head
begins; of `Extras/primes_short_intervals.ml` and of `Extras/baez_duarte.ml` the two statements
with which each head begins; of `Extras/cramer_mean_value.ml` the statement with which its head
begins; of `Extras/kummer_prime_power.ml` the four statements with which its head begins, not the
lemma `KUMMER_PRIME_POWER_ORDER` and the three facts on the cyclotomic fields of 2-power order
(`CYCLOTOMIC_FIELD_SQRT_2`, `CYCLOTOMIC_FIELD_NO_SQRT_2`, `CYCLOTOMIC_FIELD_NO_FOURTH_ROOT_2`),
which its head states as well; of `Extras/hasse_density.ml` the four statements with which its
head begins; of `Extras/piltz_divisor_problem.ml` the statement with which its head begins, not
the two lemmas on the number of the tuples (`PD_TUPLES_DSERIES`, `PD_TUPLES_BOUND`), which its
head states as well; and of `Extras/dirichlet_divisor_problem.ml` the first statement of its head,
not the form with the constant 8 (`DDP_DIVISOR_SUM`) and the bounds for the harmonic numbers
(`DDP_HARMONIC_EULER`), which its head states as well. No theorem of `Extras/zero_pair_sums.ml`,
of `Extras/hasse_orders.ml`, of `Extras/dirichlet_polar_sums.ml` or of `Extras/log_power_bound.ml`
is printed: they are lemmas here. Of the four new files of consequences of abc the check file
prints the seven theorems that the head of `Extras/abc_consequences.ml` lists, and of
`Extras/abc_app_silverman.ml` the count `ABC_APP_NON_WIEFERICH_COUNT` beside
`ABC_APP_NON_WIEFERICH`. Of `Extras/landau_formula.ml` they print the three statements with which
its head begins; of `Extras/explicit_formula.ml` and of `Extras/xi_hadamard_product.ml` the
statement with which each head begins; of `Extras/mason_stothers.ml` the two statements with which
its head begins; of `Extras/littlewood_critical_lfunctions.ml` the four and of
`Extras/lfunction_zero_gaps.ml` the five statements with which each head begins; of
`Extras/selberg_mean_square.ml` the first statement of its head, not the form for every h
(`SMS_MEAN_SQUARE_ALL`), which its head states as well; of `Extras/primes_almost_all_intervals.ml`
the three statements with which its head begins; of `Extras/xi_partial_fractions.ml` the first
statement of its head, not the rate and the derivatives (`XI_PARTIAL_FRACTIONS_RATE`,
`XI_LOGDERIV_DERIVATIVES`) and the two lemmas on the symmetry of the ordinates
(`XI_ORDINATES_SYMMETRIC`, `XI_SUM_REFLECT`), which its head states as well; of
`Extras/zeta_zeros_inverse_squares.ml` the three statements with which its head begins; of
`Extras/li_criterion.ml` the three statements with which its head begins; of
`Extras/abc_app_squarefree_values.ml` the two statements with which its head begins and the two
steps `SQUAREFREE_VALUES_SMALL_PRIMES` and `ABC_APP_SQUAREFREE_LARGE_SQUARES`; and of
`Extras/squarefree_values_sieve.ml` the third statement of its head
(`SQUAREFREE_VALUES_QUADRATIC`), not the first two (`INT_POLY_ROOTS_MOD_SQUARE`,
`SQUAREFREE_VALUES_SIEVE`). No theorem of `Extras/landau_contour.ml`, of
`Extras/zeta_logderiv_reflection.ml`, of `Extras/digamma_bound.ml`, of
`Extras/perron_sharp_kernel.ml`, of `Extras/zero_pairs_low_high.ml`, of
`Extras/xi_local_formula.ml`, of `Extras/digamma_values.ml` or of `Extras/prime_square_sieve.ml`
is printed: they are lemmas here. Of `Extras/prime_gaps_squares.ml` they print the three
statements with which its head begins; of `Extras/zeta_at_zero.ml` the first statement of its head
(`ZETA_DERIV_0`), not the three values that follow it there (`ZETA_LOGDERIV_0`,
`XI_LOGDERIV_AT_1`, `XI_LOGDERIV_AT_0`); of `Extras/cramer_mean_limit.ml` the statement with which
its head begins; of `Extras/schmidt_oscillation.ml` the first statement of its head, not the
moments (`SCH_FOURIER_MEAN`), which its head states as well; of `Extras/nicolas_criterion.ml` the
two statements with which its head begins; and of `Extras/abc_app_squarefree_gaps.ml` the first
statement of its head, not the step `ABC_APP_SQUARE_FACTORS_CONSECUTIVE`, which its head states as
well. No theorem of `Extras/zero_log_mean.ml` is printed: they are lemmas here.

## 4. The groups of files

The files of `Tensor/`, `RH/`, `ABC/` and `Beal/` by the beginning of their names.

`Tensor/`: 284 files.

| group | files | lines |
|---|---:|---:|
| `tr_tensor_` | 114 | 92,050 |
| `rh_price_` | 48 | 17,790 |
| `tr_schanuel_` | 39 | 29,717 |
| `tr_shared_` | 25 | 13,954 |
| `rh_tensor_` | 19 | 6,173 |
| `tr_arith_` | 15 | 5,407 |
| `tr_matrix_` | 5 | 765 |
| 15 groups of one or two files | 19 | 7,685 |

`RH/`: 685 files.

| group | files | lines |
|---|---:|---:|
| `rh_pressure_` | 118 | 48,527 |
| `rh_activation_` | 87 | 25,198 |
| `rh_resonance_` | 66 | 21,693 |
| `rh_reflection_` | 65 | 20,531 |
| `rh_clock_` | 53 | 21,857 |
| `rh_primes_` | 35 | 6,780 |
| `erh_activation_` | 27 | 7,539 |
| `erh_primes_` | 26 | 6,104 |
| `oai_linear_` | 25 | 3,076 |
| `rh_tensor_` | 20 | 5,180 |
| `erh_clock_` | 16 | 5,156 |
| `erh_resonance_` | 16 | 5,725 |
| `rh_comparison_` | 15 | 2,314 |
| `rh_read_` | 13 | 4,047 |
| `rh_price_` | 12 | 2,241 |
| `rh_label_` | 11 | 3,168 |
| `erh_comparison_` | 10 | 1,384 |
| `erh_hecke_` | 9 | 4,697 |
| `rh_digit_` | 8 | 3,587 |
| `rh_angular_` | 7 | 1,911 |
| `rh_marginal_` | 7 | 3,415 |
| `erh_digit_` | 6 | 2,639 |
| `erh_reflection_` | 5 | 1,395 |
| `erh_grh_` | 4 | 885 |
| `rh_spectral_` | 4 | 1,067 |
| `erh_tate_` | 3 | 3,576 |
| 17 groups of one or two files | 17 | 3,045 |

`ABC/`: 248 files.

| group | files | lines |
|---|---:|---:|
| `abc_cost_` | 46 | 13,264 |
| `abc_rational_` | 31 | 7,015 |
| `abc_decoder_` | 28 | 11,149 |
| `abc_polar_` | 27 | 12,566 |
| `abc_transport_` | 24 | 7,774 |
| `abc_witt_` | 19 | 5,609 |
| `abc_assembly_` | 10 | 2,554 |
| `abc_count_` | 8 | 3,101 |
| `abc_height_` | 7 | 1,703 |
| `abc_split_` | 7 | 2,788 |
| `abc_zero_` | 7 | 2,783 |
| `abc_app_` | 6 | 2,910 |
| `abc_residual_` | 6 | 1,398 |
| `abc_vanishing_` | 6 | 3,144 |
| `abc_scale_` | 3 | 218 |
| 12 groups of one or two files | 13 | 2,231 |

`Beal/`: 774 files.

| group | files | lines |
|---|---:|---:|
| `beal_probe_` | 74 | 37,860 |
| `beal_calibration_` | 49 | 25,005 |
| `beal_klein_` | 42 | 20,395 |
| `beal_cyclic_` | 39 | 13,793 |
| `beal_sensor_` | 37 | 14,464 |
| `beal_jet_` | 36 | 26,909 |
| `beal_gauss_` | 34 | 13,719 |
| `beal_cone_` | 32 | 14,211 |
| `beal_pair_` | 32 | 6,547 |
| `beal_profile_` | 31 | 18,058 |
| `beal_window_` | 31 | 12,063 |
| `beal_bose_` | 29 | 17,610 |
| `beal_degree_` | 25 | 15,490 |
| `beal_mordell_` | 21 | 6,672 |
| `beal_jets_` | 20 | 14,575 |
| `beal_spectral_` | 20 | 9,258 |
| `beal_lib_` | 19 | 9,594 |
| `beal_neutral_` | 19 | 8,455 |
| `beal_sector_` | 18 | 6,839 |
| `beal_edwards_` | 16 | 7,505 |
| `beal_segre_` | 16 | 8,996 |
| `beal_width_` | 16 | 14,060 |
| `pbeal_m4_` | 11 | 6,334 |
| `beal_power_` | 8 | 3,102 |
| `beal_scaled_` | 8 | 2,887 |
| `beal_twocubes_` | 6 | 2,806 |
| `pbeal_search_` | 6 | 1,669 |
| `beal_mean_` | 5 | 1,463 |
| `beal_rate_` | 5 | 3,343 |
| `pbeal_m5_` | 5 | 2,368 |
| `beal_packet_` | 4 | 1,145 |
| 54 groups of one or two files | 60 | 96,882 |

## 5. What was taken out

The proofs were developed in a larger tree, whose five loads read 3,062 files: 286 of
HOL Light (not here) and 2,775 files of the proofs, with 1 data file. Before this repository was cut from it,
every top-level phrase of those loads was recorded: the names it binds, and the names,
constants and types it uses. A phrase is kept if a theorem that the check files print
depends on it, or if it does more than bind names. Of the 136,308 phrases, 26,353 are not kept:
209 files went whole, and 1,244 files of the repository are cut down, by 18,690 phrases; each of
them says so in a notice at its head (`Pruned for this repository: ..`).
The code that is kept is as it was written, but for
the directories of the files, the names of 10 of the 13 top files, and the paths in the
lines that load files. The comments of 1,189 files were revised after the cut.
One of the files that are cut down has grown since: `RH/erh_tate_polar.ml`, of which the cut kept
15 of 18 theorems, has three theorems more, added for the prime ideal theorem of `Extras/`
(`ERH_TATE_POLAR_UPPER_BOUNDED`, `ERH_TATE_POLAR_ALGEBRA_EXPLICIT`,
`ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH`), and two of its lemmas a conjunct more; its notice says so.
The numbers of this section are those of the cut.
The files of `Extras/` other than `Extras/beal_fermat_direct.ml` and its check file were written
after the cut: nothing was taken out of them, and this section does not count them. The
consequences of the abc conjecture need 15 theorems that the cut took out, 2 of `ABC/abc_basic.ml`
and 13 of `ABC/abc_app_lib.ml`: `Extras/abc_app_restored.ml` has them again, with the statements
and the proofs that they had.
`Extras/abc_app_restored_belyi.ml` has 4 more in the same way: 2 lemmas of
`ABC/abc_app_belyi_lib.ml`, which the proof of Roth's theorem needs, and `ABC_APP_BELYI_P1` of
`ABC/abc_app_belyi.ml` and `ABC_APP_LANGEVIN` of `ABC/abc_app_langevin.ml`, which the check files
now print.
The six files `Extras/tate_restored_*.ml` have 349 more in the same way, definitions, theorems and
tactics of eleven files of `Elliptic/`: Tate's algorithm at a prime of a number field
(`Elliptic/nftate.ml`), minimal models and the Kodaira types (`Elliptic/nfminimal.ml`,
`Elliptic/nftamagawa.ml`, `Elliptic/minimal.ml`, `Elliptic/kodaira.ml`) and single lemmas of six
more files. Szpiro's conjecture needs them.

## 6. Files in directories that HOL Light has too

No file of this repository stands at a path that HOL Light has: none hides a file of HOL
Light. The files here in `ANT/`, `Algebra/`, `Baker/`, `Library/`, `Multivariate/`, `Sieve/` are files of
these proofs that carry the name of a directory of HOL Light because of what they are about.
