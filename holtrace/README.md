# Re-checking the proofs with HOLTrace

[HOLTrace](https://holtrace.cr.yp.to/) (D. J. Bernstein) records a trace of every primitive
inference of a HOL Light session and checks traces independently. This directory re-checks a
load of this repository, from HOL Light's core through the files of its library that the load
reads to the theorems that its check file prints: its *headline theorems* here.

## What is re-checked and what is not

RE-CHECKED, each load by itself: `RH/check.ml` (67 headline theorems), `ABC/check.ml` (6),
`H10/check.ml` (11), `H10/check_undecidability.ml` (the 11 and 3 more),
`Extras/check_fermat.ml` (1: Fermat's Last Theorem), `Extras/check_catalan.ml` (2: Catalan's
conjecture), `Extras/check_abc_consequences.ml` (20: consequences of the abc conjecture),
`Extras/check_mazur.ml` (2: Mazur's conjecture on the topology of rational points is false),
`Extras/check_von_koch.ml` (10: von Koch's theorem, the prime number theorem with the error
term of the Riemann hypothesis, and Mertens's theorems with that error term, the second and
the third also with their constants named (exp(-gamma) in the third), and the third as a
plain limit without the hypothesis), `Extras/check_rh_forms.ml` (5: two classical forms of
the Riemann hypothesis), `Extras/check_abc_consequences_belyi.ml` (4: more consequences of
the abc conjecture, by way of Belyi maps), `Extras/check_szpiro.ml` (2: Szpiro's conjecture
for elliptic curves over Q; with them the 16 definitions that its check file prints),
`Extras/check_lindelof.ml` (5: the Lindelof hypothesis, with bounds for the zeta function,
its reciprocal and its logarithmic derivative to the right of the critical line),
`Extras/check_mertens.ml` (9: the bound on the Mertens function, the Dirichlet series of the
Moebius function, the same bound for the Liouville function, and the determinant of
Redheffer's matrix), `Extras/check_prime_gaps.ml` (5: Cramer's theorem on the gaps between
consecutive primes, the number of the primes in short intervals, and the n-th prime with the
error term of the Riemann hypothesis), `Extras/check_primes_in_progressions.ml` (5: primes in
arithmetic progressions with the error term of the generalized Riemann hypothesis, and the
least prime in a progression), `Extras/check_least_nonresidue.ml` (2: Ankeny's theorem on the
least quadratic non-residue), `Extras/check_miller.ml` (4: Miller's primality test),
`Extras/check_prime_ideal.ml` (9: the prime ideal theorem with the error term of the extended
Riemann hypothesis, the least prime ideal of degree one, the primes that split completely in
a field that is Galois over Q, and the theorem of Frobenius with the same error term),
`Extras/check_lindelof_lfunctions.ml` (8: Dirichlet L-functions to the right of the critical
line, with the Lindelof hypothesis for them), `Extras/check_quadratic_field_primes.ml` (8:
the least prime with a given quadratic character, and the least split and the least inert
prime of a quadratic field), `Extras/check_consecutive_fourfull.ml` (2: no two consecutive
numbers are both 4-full), `Extras/check_kummer_fields.ml` (11: the Kummer fields Q(zeta_k,
a^(1/k)), from HOL Light's library alone), `Extras/check_artin.ml` (10: Artin's conjecture on
primitive roots, after Hooley, for every integer other than -1 and the squares; the theorems
for the number 2 among them), `Extras/check_prime_ideals_short.ml` (6: prime ideals of degree
one in short intervals, with the error term of the extended Riemann hypothesis),
`Extras/check_least_primitive_root.ml` (3: the least primitive root of a prime under the
generalized Riemann hypothesis, after Wang and Shoup, with Wang's exponents),
`Extras/check_zero_counting.ml` (7: the Riemann-von Mangoldt formula for the number of the
zeros of the zeta function in the critical strip, the same for the zeros on the critical
line, and what follows from it for the ordinates of the zeros: their number in a unit
interval, a bound for their gaps, the n-th ordinate with its asymptotic, and the limit of the
count), `Extras/check_franel_landau.ml` (4: the Farey fractions and the theorem of Franel and
Landau), `Extras/check_lfunction_zeros.ml` (4: the number of the zeros of the L-function
of a primitive Dirichlet character in the critical strip, with one constant for all moduli
and characters, the same for the zeros on the critical line, and what follows from it for the
ordinates of the zeros: their number in a unit interval and a bound for their gaps),
`Extras/check_landau_gronwall.ml` (3: Mertens's third theorem with Euler's constant, the
plain limit that `Extras/check_von_koch.ml` prints too, and the theorems of Landau and of
Gronwall on the extreme orders of Euler's function and of the sum of the divisors, from HOL
Light's library alone), `Extras/check_riesz.ml` (6: the criteria of M. Riesz, of Hardy and
Littlewood and of Baez-Duarte for the Riemann hypothesis, in the direction from the
hypothesis: the bounds for the two series and for the numbers of Maslanka, and the two series
and the numbers of Maslanka as sums over the Moebius function),
`Extras/check_squarefree.ml` (5: the number of the squarefree and of the k-free numbers up to
x, with the elementary error term and with that of the Riemann hypothesis, and the density of
the squarefree numbers), `Extras/check_littlewood.ml` (6: Littlewood's bounds on the line 1
for the zeta function and for Dirichlet L-functions, with their logarithmic derivatives, and
a bound for character sums), `Extras/check_abc_powers.ml` (11: more consequences of the abc
conjecture: the powerful values of polynomials and the conjecture of Schinzel and Tijdeman,
for the polynomials with rational coefficients and at least three simple roots and again for
those with integer coefficients, of degree at least 3 and without multiple root; the prime
factors of 2^n - 1; the squarefree values of a polynomial with integer coefficients and
without multiple root: the density of the n for which the value is squarefree, which is the
product over the primes of the local densities and is positive if and only if no square of a
prime divides all the values (a theorem of Granville), infinitely many squarefree values in
that case, the two steps of the proof, and the density for the polynomials of degree at most
2 without the abc conjecture; and a squarefree number in every interval (x, x + x^e] for
every e > 0 and all large x), `Extras/check_littlewood_critical.ml` (10: Littlewood's bounds
for the zeta function near the critical line, from above and from below and with its
logarithmic derivative, his bound for it on the critical line and in the closed half-plane to
its right, the bound sqrt x exp(C log x / log log x) for the Mertens function and for the sum
of the Liouville function, the order of the zeta function in the left half of the critical
strip, and bounds for its moments on the critical line), `Extras/check_zero_gaps.ml` (5: the
Riemann-von Mangoldt formula with Littlewood's remainder, of the order of log T / log log T,
the same for the zeros on the critical line, and what follows from it: the number of the
zeros with ordinate in an interval of length at most 1, for T >= C a zero with ordinate in
the interval (T, T + C / log log T], and a bound for the order of a zero),
`Extras/check_cramer.ml` (3: Cramer's mean value theorem: the integral of (psi(x) - x)^2 over
the interval [X, 2X] is at most C X^2; the constant in it: 1/log X times the integral of
((psi(x) - x)/x)^2 over [1, X] tends to a positive number, which is the sum of the
m^2/|rho|^2 over the zeros rho of the zeta function on the critical line, m being the order
of rho; and the theorem of E. Schmidt on the oscillation of psi(x) - x: there is a c > 0 such
that it is at least c sqrt x for arbitrarily large x and at most -c sqrt x for arbitrarily
large x), `Extras/check_hasse.ml` (4: Hasse's densities: the
number of the primes up to x that divide some number 2^n + 1, and of the primes p for which
an odd prime q divides the order modulo p of an integer that is not a q-th power, with the
error term of the extended Riemann hypothesis, and the densities 17/24 and q / (q^2 - 1) of
these primes among the primes), `Extras/check_piltz.ml` (2: the divisor problem of Piltz,
the number of the k-tuples of positive integers with product at most x up to O(x^(1/2 + e)),
and Dirichlet's theorem on the sum of the number of the divisors, with the error term
O(x^(1/2))), `Extras/check_landau.ml` (3: Landau's formula: for every real x > 1 the sum of
x^rho over the zeros rho of the zeta function on the critical line with ordinate between 0
and T is -T/(2 pi) times the von Mangoldt function at x, which counts as 0 where x is no
natural number, up to O(log T), with a constant that depends on x; the same for the sum of
x^(i g) over the ordinates g, and for the sum of cos(g log x)),
`Extras/check_explicit_formula.ml` (1: the explicit formula for
Chebyshev's function psi with the sum over the zeros of the zeta function cut at a height T:
psi(x) is x minus the sum of x^rho/rho over the zeros rho on the critical line with ordinate
at most T in absolute value, up to a constant times (x/T + 1) log^2(xT)),
`Extras/check_mason_stothers.ml` (2: the theorem of Mason and Stothers, which is the abc
conjecture for polynomials, and Fermat's Last Theorem for polynomials, from HOL Light's
library alone), `Extras/check_littlewood_lfunctions.ml` (9: Littlewood's theorems for
Dirichlet L-functions, with one constant for all moduli: his bounds near the critical line,
from above and from below and with the logarithmic derivative, his bound on the critical line
and in the closed half-plane to its right, and for a primitive character the number of the
zeros in the critical strip with Littlewood's remainder, the same for the zeros on the
critical line, and what follows from it: the number of the zeros with ordinate in an interval
of length at most 1, a zero with ordinate in a short interval behind every large T, and a
bound for the order of a zero), `Extras/check_selberg.ml` (7: Selberg's theorem on primes in
almost all short intervals: the mean square of psi(x + h) - psi(x) - h for x between X and
2X, for log^2 X <= h <= X, and what follows from it: the measure of the x for which the
interval (x, x + h] has no prime, the measure of the x for which the number of its primes is
far from h / log x, and a prime in almost all intervals (x, x + f(x) log^2 x] when f tends to
infinity; and for the gaps between consecutive primes, p' being the least prime above the
prime p: the gaps p' - p >= h that begin at primes p <= x add up to at most C x log^2 x / h;
the squares of the gaps to at most C x log^3 x; and at most C log^3 N of the n <= N have no
prime between n^2 and (n + 1)^2), `Extras/check_li_criterion.ml` (9: the zeros of Riemann's
function xi: the partial fractions of its logarithmic derivative and Hadamard's product over
the zeros, the sum of the inverse squares of their absolute values, the numbers of Li as sums
over the zeros, and Li's criterion in the direction from the hypothesis: these numbers are
not negative; the common value 1 + gamma/2 - log(4 pi)/2 of the sum of the inverses of the
zeros and of the first number of Li; no zero of the zeta function in the critical strip with
ordinate at most 6 in absolute value; and the value -log(2 pi)/2 of the derivative of the
zeta function at 0) and `Extras/check_nicolas.ml` (2: Nicolas's criterion in the direction
from the Riemann hypothesis: for all large x, exp(gamma) log theta(x) is less than the
product of 1/(1 - 1/p) over the primes p <= x, where gamma is Euler's constant and theta(x)
the sum of log p over these primes; and N/phi(N), with Euler's function phi, is greater than
exp(gamma) log log N for the product N of the primes up to n, for all large n). These are 319
of the 322 headline theorems that the joint load `check.ml` of the main README prints.

NOT RE-CHECKED: `Beal/check.ml`, that is `BEAL_CONJECTURE`, `BEAL_FERMAT` and
`BEAL_SPECTRAL_INEQUALITY`, and with it the joint load `check.ml`. These three theorems have
the check of HOL Light's kernel in the ordinary load, as the main README tells, and no check
by HOLTrace. The reason is size, not a check that failed. The load of `Beal/check.ml` traces
like the others up to its finite searches (`Beal/beal_pair_search_*.ml`). The searches are
proofs by inference with about 1.4 billion leaves, on theorems that carry 10 to 40 hypotheses
and more, and a trace writes every one of them with its hypotheses. We traced a part of the
first of the twelve large pieces: by that measurement the whole trace would be 1.3 to 2 TB,
the traced load would take 9 to 17 days, and the replay as it is would not finish (it keeps
every theorem that a segment names for later ones). `run_holtrace.sh` refuses these two check
files, so that nobody starts such a job without meaning to.

Fermat's Last Theorem IS re-checked, through `Extras/check_fermat.ml` (`BEAL_FERMAT_DIRECT`,
which has the statement of `BEAL_FERMAT`): the direct proof, which takes one height bound
from the proof of Beal's conjecture and loads none of its searches. So is Catalan's
conjecture, through `Extras/check_catalan.ml` (`CATALAN_CONJECTURE` over the natural numbers,
`CATALAN_CONJECTURE_INT` over the integers): its proof too takes one height bound from the
proof of Beal's conjecture and loads none of its searches.

## The three checks

Three tools check a load:

1. **HOLTrace's C checker** (`holtrace-verify`). It is written independently of HOL Light and
   verifies every inference of a trace.
2. **A replay through HOL Light's own kernel**, in one fresh session that has loaded HOL
   Light's core and nothing else. The replay *matches* every constant of a trace that the
   session has: the kernel checks that the trace's definition is alpha-equivalent to the
   session's. A constant that the session does not have is defined as the trace defines it.
   No axiom is made. At the end every headline theorem must have been restored, without
   hypotheses, and the session must hold the three axioms of HOL Light and no other.
3. **A link check without HOL Light** (`seglink.py`). With the C checker it makes a second
   complete route, which uses neither HOL Light's kernel nor OCaml.

The load is traced in ONE session of HOL Light whose trace is *cut into segments*. Every
segment is a HOLTrace file. The C checker judges each segment by itself; the replay restores
all segments in order in one session; the link check reads what joins them.

The statements of most headline theorems use constants of HOL Light's library and of this
repository (`riemann_zeta`, `dedekind_zeta`, `number_field`, `rational_field`, `diophantine`,
...). A session that has only the core cannot parse them. So the theorems that the checks
reach are tied to the theorems that the check file prints by *digests of the statement and of
every definition under it*, computed three times: see "Which statements were re-checked".

The method and the tracer with cuts are those of the directory `holtrace/` of the repository
[Fermat](https://github.com/hol-light-family/Fermat) of this family. New here: one work
directory serves all the loads; a load has many headline theorems, and their statements are
compared by digests that reach down through the definitions; the traced session leaves HOL
Light's kernel file unchanged; and the segments of a run can be pruned to its headline
theorems.

## Why segments

HOLTrace's tracer keeps every type, term and theorem of a session in its tables until the
session ends, and so do the C checker and the replay while they read a trace: memory grows
with the trace. The loads of this repository write from 2.5 GB of trace (the abc conjecture) upward,
and three that read HOL Light's library alone 0.9 to 1.2 GB (the tables of the results
have them). The README of the Fermat repository tells what one file of 6.27 GB needed there:
129 GiB for the tracing session, 38 GiB for the C checker, 35 GiB for the replay of the
pruned trace. With segments the memory no longer grows with the trace: the three processes of
the run of `RH/check.ml`, which wrote 3.7 GB, needed 2.9, 2.0 and 0.9 GiB at their peaks.

The files of a load call one another through `needs`, to a great depth and between their own
proofs, so a load cannot be split into parts that are traced each in a session of its own. One
session is traced, and its trace is cut.

## What a cut does

The tracer `holtrace_save_cut.ml` is HOLTrace's `holtrace_save.ml` with one addition, the cut.
A cut falls between two phrases of a file: the loader `holtrace_loader.ml` asks behind every
phrase whether the open segment has reached its size (`HT_SEGMENT_MB`, 50 MB). A segment that
reaches three times that size inside one phrase is cut there, at the entry of a rule
(`HT_HARD_MB`). Two phrases of the 46 loads write so much: the proof of `CATALAN_CONJ_EVAL`
in `Extras/catalan_conjecture.ml`, which evaluates 1,583 numbers, and the proof of
`FOURFULL_CANDIDATES` in `Extras/consecutive_fourfull.ml`, a search through the odd 4-full
numbers below 2^63. The run of `Extras/check_catalan.ml` was cut once inside the first; the
run of `Extras/check_consecutive_fourfull.ml`, which reads both files, once inside the first
and eight times inside the second. No other run was cut so, but
our trials of the method were. A cut closes the file of the segment, opens the next and
empties the tables of the tracer, so the memory of the tracing session is bounded by one
segment and by what the session itself holds. Every segment is a HOLTrace file of its own:

1. **Types and terms again.** Behind a cut a type or a term is written again when it is met:
   the numbers in a HOLTrace file count from its start.
2. **Definitions again.** A constant or a type is defined again, by the line of its first
   definition, before its first use in a segment: a checker of one file knows the definitions
   of that file only. That all segments define a name in the same way is checked by the replay
   and by the link check.
3. **Theorems of earlier segments.** A theorem of an earlier segment that a rule is given
   enters the segment as an *axiom line* with its statement. So that such a line can be
   answered, every theorem of a segment that is still alive in the session at its cut (a weak
   array and a full garbage collection tell which) gets a name `HTL_1`, `HTL_2`, ... in the
   segment before its file is closed. A closed segment is final, so the C checker and the
   replay can run behind the tracer.
4. **Hypotheses.** An axiom line has no hypotheses. A theorem `a1, ..., an |- c` that is alive
   at a cut is named in a discharged form that is built from equality and lambda alone,

   ```
   D(a, c) = (((\f. f a c) = (\f. f TT TT)) = a)      TT = ((\x:bool. x) = (\x:bool. x))
   ```

   derived in the segment by the primitive rules. A later segment that needs the theorem gets
   the axiom line of that form and takes it apart again by the primitive rules. No defined
   constant is used, so a cut may fall anywhere, also in the files that define the logical
   constants.

The tracer is not trusted for any inference: the checks of the inferences take nothing from
the traced session but the segments.

## The kernel of the traced session

HOLTrace installs its tracer in two ways. `install+hashtt` also patches the kernel: every
type, term and theorem gets a field with a hash, so that the tracer finds in its tables at
once what it has written before. `install` leaves the kernel file as it is; the tracer then
uses OCaml's generic hash tables and is slower.

The patch changes no rule of inference, but it changes what OCaml's generic functions see of
a term: `Hashtbl.hash` of a term is another number. A hash table of terms is then walked in
another order, and so is every finite partial function of HOL Light with terms as its keys
(`|->`, `apply`, `graph` of `lib.ml`: trees over that hash). The procedures that fold over
them make their inferences in another order: the traces of the two kernels differ from the
arithmetic of `real.ml` in HOL Light's core onward (the same theorems by other steps). A proof
SEARCH that takes its candidates from such a structure can take another course altogether.
HOL Light's `smt.ml` does (its tactics `SMT_TAC` and `ASM_SMT_TAC` are called 44,304 times in
this repository), and two loads met it when we traced them with the patched kernel:

- `RH/check.ml`: in `RH/rh_pressure_pl_cvx.ml` the proof of `RH_PL_IS_REC_SUP` (one call of
  `ASM_SMT_TAC`) takes 0.1 s with the unchanged kernel and had not ended after 77 minutes
  with the patched one, with tracing and without;
- `H10/check.ml`: in `Modular/weierstrass.ml` a call ends with `SMT: no proof found`.

The load of `ABC/check.ml` met no such case; `Extras/check_fermat.ml` met a third (a search
in `Beal/beal_profile_support_lsc.ml` that goes on and on). The loads of
`Extras/check_catalan.ml` and `Extras/check_consecutive_fourfull.ml`, which read that file
too, were not tried with the patched kernel; nor were the loads of
`Extras/check_abc_consequences.ml` and `Extras/check_mazur.ml`, which read the files of
`ABC/check.ml` and of `H10/check.ml`, nor the thirty-one loads of `Extras/` that read
`RH/riemann_hypothesis.ml` and with it `RH/rh_pressure_pl_cvx.ml`, nor those of
`Extras/check_kummer_fields.ml`, `Extras/check_landau_gronwall.ml` and
`Extras/check_mason_stothers.ml`, which read HOL Light's library and five, three and two
files of their own, nor those of `Extras/check_abc_consequences_belyi.ml`,
`Extras/check_szpiro.ml` and `Extras/check_abc_powers.ml`, which read the files of
`ABC/check.ml` too (the last all but six of them). Nothing is wrong in either kernel: the
rules are the same, and every proof of this repository goes through in HOL Light as it is.
What depends on the order is how some automatic proofs are FOUND. A traced session should be
the load that a reader knows, so the script traces in a copy of HOL Light whose KERNEL FILE
IS UNCHANGED, where every proof runs exactly as in a load without HOLTrace.

Without the hash in the kernel's terms the tracer needs another way to find what it has
written. OCaml's generic hash tables, which HOLTrace's plain install falls back on, hash a
value by its first 10 leaves: on a trial they made the tracer 2.75 times slower than the
patched kernel, and worse as a segment grew. `plain_tracer.py` makes from
`holtrace_save_cut.ml` a tracer whose tables are keyed by the NUMBERS of the parts of a type,
term or theorem, with a cache from the address of an object to its number as a hint. It
writes the segments that HOLTrace's plain install writes, byte for byte (compared on a short
trial). Against the tracer of the patched kernel it is 5 to 20 per cent slower on HOL Light's
library and two to four times faster on files that repeat inferences on large terms
(`Tensor/tr_tensor_diagonal_*.ml`): the load of `ABC/check.ml` took 1 h 30 min with it and 1 h
38 min with the patched kernel.
`HT_HASHTT=1` selects the patched kernel for a load that is known to go through with it.

## Who checks what, and what each cannot see

- **`holtrace-verify`** (HOLTrace's C checker, unchanged) reads ONE segment and checks every
  inference in it, given the axiom lines and the definitions of that segment. It cannot see
  what joins the segments: it takes an axiom line as given, whether it states an axiom of HOL
  Light, a theorem of an earlier segment or anything else, and it does not know how another
  segment defines a name. It accepts all five controls below.
- **The replay** (`replay_segments.ml`, with HOLTrace's restore function `holtrace_restore.ml`,
  unchanged, in a copy of HOL Light whose kernel file is unchanged) restores all segments in
  order in ONE session: every inference is made again by the kernel of HOL Light, and every
  theorem line is compared with the theorem that the kernel made. New axioms are forbidden. An
  axiom line that is not an axiom of the session is answered only by a theorem that an EARLIER
  segment named `HTL_n` and that has exactly the statement of the line; otherwise the restore
  fails. A definition of a constant or a type that the session has, from HOL Light's core or
  from an earlier segment, must agree with the session's, or the restore fails (for a constant
  the kernel compares the two definitions up to the names of bound variables; for a type the
  two theorems of the definition must be the session's); what the session does not have is
  defined. At the end the theorems that the last segment names with the names of the headline
  theorems are printed, their digests are computed from the kernel of this session, and the
  axioms of the session are printed. This route is complete by itself. It trusts the kernel of
  HOL Light, OCaml, and the restore function and the replay script for what they do with the
  kernel's answers. It reads no file of the proofs: what it shows is that the restored
  statements have a derivation from the three axioms by the rules of the kernel.
- **The link check** (`seglink.py`, Python, without HOL Light) reads all segments in order
  and checks only what joins them: (1) every axiom line states one of the three axioms of HOL
  Light, which are built into the script, or the statement of a theorem without hypotheses
  that an EARLIER segment names (statements are compared for equality, by SHA-256 of their
  structure); (2) a constant has one definition over all segments, and so has a type, and a
  segment gives a name to one theorem only; (3) the last segment names every headline theorem,
  without hypotheses. With `holtrace-verify` accepting every segment, the segments are then
  one proof from the three axioms. What it cannot see: it checks no inference, and it trusts
  SHA-256. It computes the digests of the headline statements from the lines of the last
  segment, and it writes the statements and all definitions under them out for reading
  (`top.txt` of a run).

## Which statements were re-checked

A check that accepts says that SOME statement has a derivation. Which one, is settled in three
ways, each for what it can do.

**Statements over the core: parsed.** Twenty headline statements use no constant outside HOL
Light's core: `BEAL_FERMAT_DIRECT` of `Extras/check_fermat.ml`, Fermat's Last Theorem;
`CATALAN_CONJECTURE` and `CATALAN_CONJECTURE_INT` of `Extras/check_catalan.ml`, Catalan's
conjecture over the natural numbers and over the integers; `GREEN_TAO_CLASS_17_MOD_56` of
`H10/check.ml`; `ABC_MAIN_COPRIME`, a lemma among the headline theorems of the abc conjecture;
twelve of the twenty consequences of the abc conjecture of `Extras/check_abc_consequences.ml`
(all but `ABC_APP_HALL_WEAK`, `ABC_APP_FERMAT_TYPE_CURVES`, `ABC_APP_COCHRANE_DRESSLER`,
`ABC_APP_NON_WIEFERICH_COUNT`, `ABC_APP_POWERFUL_FIBONACCI`, `ABC_APP_NON_WALL_SUN_SUN_COUNT`,
`ABC_APP_NON_WALL_SUN_SUN` and `ABC_APP_NON_WIEFERICH_PROGRESSION`); `PRIMES_BETWEEN_CUBES` of
`Extras/check_prime_gaps.ml`: from some number on there is a prime between any two consecutive
cubes; `CONSECUTIVE_FOURFULL` of `Extras/check_consecutive_fourfull.ml`: no two consecutive numbers
are both 4-full; and `ARTIN_PRIMITIVE_ROOT_INFINITE` of `Extras/check_artin.ml`: an integer is a
primitive root modulo infinitely many primes if and only if it is not -1 and not a square. The
replay parses them (`core_statements.txt`) in the session
that has the core alone, before it reads a trace, and compares the restored theorem with the
parsed term. The kernel has matched the trace's definitions of the constants with the core's
own. For these statements the replay shows by itself that the statement of the main README
has a derivation. (The replay says of every headline theorem whether its statement is over
the core: a line `@@OVER-CORE` of its log.)

**All headline statements: digests down through the definitions.** For every headline theorem
a line is computed:

```
name   hypotheses   D1   D2   constants   types   names without a definition
```

`D1` is the SHA-256 of the structure of the statement: the names and the types of its
constants and variables, bound variables by their names. `D2` is the SHA-256 of `D1` together
with the definition of every constant and every type that the statement uses, that those
definitions use, and so on down to the primitives of the logic (`=`, `@`; `bool`, `fun`, `ind`):
for a constant the digest of the term `c = t` of its definition, for a type its name, the names
of its two bijections and of its type variables, and the digests of the representing type and
of the predicate. The last columns count those constants and types and list a name that has
no definition (there must be none).

Two kinds of names in HOL Light come from a counter and so depend on everything that a session
did before: the type variables `?n` that the parser invents where a quotation leaves a type
open, and the variables `_n` of `genvar`. HOL Light's library has definitions with such type
variables (`ITER`, `ring_pow`, `permutes`, ...); a session that reads the same files in
another order gives them other numbers. So before a statement or a definition is digested,
its names of these two forms are numbered `?1`, `?2`, ... and `_1`, `_2`, ... in the order in
which the term has them (`statement_digest.ml` says exactly how). All names of these forms are
renamed and no others, so two terms get the same digest only if they are the same up to a
one-to-one renaming of generated names. A statement without such names has the digest of its
structure as it is. The lines then depend on the statement and its definitions and on nothing
else of the session: a theorem that two check files both print has the same line in both loads.
(We laid the 88 lines of a load of `check.ml` without tracing, the five proofs in one session,
beside the lines of the loads of the single check files: the same, byte for byte. That was
before `check.ml` loaded the forty-one other proofs of `Extras/`, from Catalan's conjecture
on: the 88 statements have not changed since, and for the 234 theorems of those forty-one
there are the lines of the loads of their forty-one check files of `Extras/` alone.)

The line is computed three times, from three sources:

- by the **traced session** at the end of its load, from its own kernel (`statement_digest.ml`:
  the kernel's list of definitions and HOLTrace's list of type definitions). This is the
  session in which the check file printed the theorems, as in every load;
- by the **replay**, from the kernel of the session that restored the segments: for the
  theorem that the last segment names, and the definitions that the restore made or matched;
- by the **link check**, in Python, from the lines of the last segment, which the C checker
  verified; the link check has made sure that all segments define a name in the same way.

The three files must be equal, byte for byte, and `run_holtrace.sh` ends well only if they
are. Then the theorem that the kernel derived again, and the theorem that the C checker
verified, is the theorem of the traced session: the same statement about constants and types
with the same definitions, all the way down. What the traced session printed for these
theorems is kept (`printed.txt` of a run) and can be laid beside the main README.

An optional fourth computation, `untraced_statements.sh`, takes the tracer out of this tie:
one more session loads the check file WITHOUT tracing, in the copy of HOL Light whose kernel
file is unchanged and from the files of the repository as they are, and writes the same lines.

**For reading.** The replay prints every restored headline theorem (lines `@@THM` of
`replay.log`): the printer is that of a session that has only the core, so a constant of the
library appears under its own name (`complex_mul`, `vector_add`) and not as `*` or `+`. The
link check writes every headline statement, with all types, and every definition under them
to `top.txt`.

What a reader has to trust here, and what not, is in the last section.

## Pruned segments

A traced load proves much that its headline theorems do not use: lemmas of the library that
the proof never calls, and the many proofs that an automatic prover makes and throws away.
HOLTrace has a pruner, `holtrace-prune`: it takes one trace file and the names of the theorems
to keep, and writes the lines that those theorems depend on. `prune_segments.sh WORK_DIR
RUN_NAME` applies it to the segments of a finished run. A segment depends on earlier segments
through its axiom lines, so the segments are pruned from the last one backwards:

1. the last segment is pruned to the headline theorems;
2. every axiom line that a pruned segment still has, and that is not one of the three axioms
   of HOL Light, states a theorem that an earlier segment names `HTL_n`; that name is then
   *wanted* in that segment;
3. a segment is pruned to its wanted names when all later segments are pruned.

This is the pruning of the whole trace to the headline theorems, done through the cuts. The
pruned segments are HOLTrace files like the others, and the script checks them as the others
were checked: the C checker on every pruned segment, a replay of all of them in one fresh
session, the link check, and the comparison of the headline lines with those of the traced
session. So nothing has to be trusted about the pruner or about the script that drives it: if
either dropped a line that is needed, a check would refuse. What a pruned trace no longer has
is the rest of the session: it is a derivation of the headline theorems, not a record of the
load.

Measured on our runs, the segments as traced against the pruned segments (sizes in GB; the
inferences are the count of the C checker):

| check file | trace | pruned | of it | inferences | pruned | of them |
| --- | --- | --- | --- | --- | --- | --- |
| `RH/check.ml` | 3.70 | 1.49 | 40 % | 122,920,193 | 44,997,196 | 37 % |
| `ABC/check.ml` | 2.68 | 0.98 | 37 % | 87,911,940 | 28,424,901 | 32 % |
| `H10/check.ml` | 3.85 | 1.58 | 41 % | 128,107,886 | 47,486,046 | 37 % |
| `H10/check_undecidability.ml` | 3.89 | 1.59 | 41 % | 129,344,467 | 47,981,368 | 37 % |
| `Extras/check_fermat.ml` | 3.39 | 1.30 | 38 % | 112,461,197 | 38,459,656 | 34 % |
| `Extras/check_catalan.ml` | 3.65 | 1.46 | 40 % | 119,314,588 | 42,155,968 | 35 % |
| `Extras/check_abc_consequences.ml` | 2.71 | 1.00 | 37 % | 88,795,170 | 28,920,710 | 33 % |
| `Extras/check_mazur.ml` | 3.85 | 1.58 | 41 % | 128,129,359 | 47,499,423 | 37 % |
| `Extras/check_von_koch.ml` | 3.04 | 1.22 | 40 % | 100,313,169 | 36,007,433 | 36 % |
| `Extras/check_rh_forms.ml` | 3.02 | 1.19 | 39 % | 99,622,932 | 35,196,931 | 35 % |
| `Extras/check_abc_consequences_belyi.ml` | 2.87 | 0.99 | 35 % | 94,822,909 | 28,966,852 | 31 % |
| `Extras/check_szpiro.ml` | 3.00 | 1.00 | 33 % | 98,766,328 | 29,052,098 | 29 % |
| `Extras/check_lindelof.ml` | 3.04 | 1.20 | 39 % | 100,178,522 | 35,392,113 | 35 % |
| `Extras/check_mertens.ml` | 3.04 | 1.20 | 39 % | 100,201,701 | 35,435,031 | 35 % |
| `Extras/check_prime_gaps.ml` | 3.04 | 1.22 | 40 % | 100,363,023 | 35,999,957 | 36 % |
| `Extras/check_primes_in_progressions.ml` | 3.70 | 1.54 | 41 % | 123,349,019 | 46,514,653 | 38 % |
| `Extras/check_least_nonresidue.ml` | 3.69 | 1.51 | 41 % | 122,876,002 | 46,054,761 | 37 % |
| `Extras/check_miller.ml` | 3.70 | 1.52 | 41 % | 123,113,950 | 46,120,708 | 37 % |
| `Extras/check_prime_ideal.ml` | 3.69 | 1.49 | 40 % | 123,103,947 | 45,141,870 | 37 % |
| `Extras/check_lindelof_lfunctions.ml` | 3.69 | 1.49 | 40 % | 122,916,399 | 45,135,055 | 37 % |
| `Extras/check_quadratic_field_primes.ml` | 3.71 | 1.52 | 41 % | 123,571,334 | 46,188,905 | 37 % |
| `Extras/check_consecutive_fourfull.ml` | 4.82 | 2.43 | 50 % | 149,358,298 | 67,866,340 | 45 % |
| `Extras/check_kummer_fields.ml` | 1.22 | 0.15 | 12 % | 44,862,583 | 5,318,799 | 12 % |
| `Extras/check_artin.ml` | 3.72 | 1.57 | 42 % | 124,202,213 | 47,112,854 | 38 % |
| `Extras/check_prime_ideals_short.ml` | 3.72 | 1.47 | 39 % | 123,716,317 | 44,538,238 | 36 % |
| `Extras/check_least_primitive_root.ml` | 3.71 | 1.54 | 42 % | 123,459,919 | 46,791,790 | 38 % |
| `Extras/check_zero_counting.ml` | 3.04 | 1.20 | 40 % | 100,346,685 | 35,507,130 | 35 % |
| `Extras/check_franel_landau.ml` | 3.04 | 1.20 | 39 % | 100,287,644 | 35,444,734 | 35 % |
| `Extras/check_lfunction_zeros.ml` | 3.69 | 1.49 | 40 % | 123,028,038 | 45,119,994 | 37 % |
| `Extras/check_landau_gronwall.ml` | 1.20 | 0.27 | 22 % | 41,228,190 | 8,328,911 | 20 % |
| `Extras/check_riesz.ml` | 3.04 | 1.20 | 39 % | 100,282,025 | 35,451,278 | 35 % |
| `Extras/check_squarefree.ml` | 3.04 | 1.20 | 39 % | 100,235,284 | 35,461,865 | 35 % |
| `Extras/check_littlewood.ml` | 3.70 | 1.58 | 43 % | 123,110,406 | 47,517,817 | 39 % |
| `Extras/check_abc_powers.ml` | 2.95 | 1.03 | 35 % | 97,673,444 | 30,085,896 | 31 % |
| `Extras/check_littlewood_critical.ml` | 3.06 | 1.24 | 41 % | 100,898,571 | 36,549,116 | 36 % |
| `Extras/check_zero_gaps.ml` | 3.06 | 1.24 | 41 % | 101,014,962 | 36,475,748 | 36 % |
| `Extras/check_cramer.ml` | 3.07 | 1.22 | 40 % | 101,624,438 | 36,087,168 | 36 % |
| `Extras/check_hasse.ml` | 3.73 | 1.52 | 41 % | 124,254,552 | 45,896,965 | 37 % |
| `Extras/check_piltz.ml` | 3.09 | 1.20 | 39 % | 102,306,236 | 35,480,260 | 35 % |
| `Extras/check_landau.ml` | 3.06 | 1.20 | 39 % | 101,220,107 | 35,620,369 | 35 % |
| `Extras/check_explicit_formula.ml` | 3.06 | 1.20 | 39 % | 101,232,957 | 35,614,834 | 35 % |
| `Extras/check_mason_stothers.ml` | 0.91 | 0.19 | 20 % | 33,832,027 | 6,372,133 | 19 % |
| `Extras/check_littlewood_lfunctions.ml` | 3.71 | 1.55 | 42 % | 123,656,254 | 46,538,561 | 38 % |
| `Extras/check_selberg.ml` | 3.08 | 1.21 | 39 % | 101,739,003 | 35,857,104 | 35 % |
| `Extras/check_li_criterion.ml` | 3.05 | 1.20 | 39 % | 100,747,272 | 35,548,609 | 35 % |
| `Extras/check_nicolas.ml` | 3.09 | 1.29 | 42 % | 102,222,294 | 37,491,021 | 37 % |
| all | 147.80 | 58.64 | 40 % | 4,896,723,754 | 1,745,209,169 | 36 % |

The pruning itself (cpu time of `holtrace-prune` over all segments and its peak memory) and the
three checks of the pruned segments (cpu time, peak memory in GiB):

| check file | pruning | C checker | replay | link check |
| --- | --- | --- | --- | --- |
| `RH/check.ml` | 49 s, 0.3 | 23 s, 0.6 | 16 min, 1.4 | 201 s, 0.3 |
| `ABC/check.ml` | 30 s, 0.3 | 14 s, 0.6 | 11 min, 1.3 | 136 s, 0.3 |
| `H10/check.ml` | 46 s, 0.2 | 24 s, 0.6 | 31 min, 1.2 | 216 s, 0.3 |
| `H10/check_undecidability.ml` | 48 s, 0.2 | 25 s, 0.6 | 31 min, 1.2 | 218 s, 0.3 |
| `Extras/check_fermat.ml` | 40 s, 0.3 | 19 s, 0.6 | 14 min, 1.4 | 177 s, 0.3 |
| `Extras/check_catalan.ml` | 43 s, 0.3 | 21 s, 0.8 | 16 min, 1.9 | 198 s, 0.4 |
| `Extras/check_abc_consequences.ml` | 30 s, 0.3 | 15 s, 0.6 | 11 min, 1.3 | 138 s, 0.3 |
| `Extras/check_mazur.ml` | 45 s, 0.2 | 23 s, 0.6 | 30 min, 1.3 | 210 s, 0.3 |
| `Extras/check_von_koch.ml` | 38 s, 0.3 | 18 s, 0.6 | 13 min, 1.4 | 167 s, 0.3 |
| `Extras/check_rh_forms.ml` | 36 s, 0.3 | 17 s, 0.6 | 12 min, 1.4 | 163 s, 0.3 |
| `Extras/check_abc_consequences_belyi.ml` | 32 s, 0.3 | 15 s, 0.6 | 11 min, 1.3 | 139 s, 0.3 |
| `Extras/check_szpiro.ml` | 31 s, 0.3 | 15 s, 0.6 | 11 min, 1.3 | 139 s, 0.3 |
| `Extras/check_lindelof.ml` | 38 s, 0.3 | 18 s, 0.6 | 12 min, 1.4 | 164 s, 0.3 |
| `Extras/check_mertens.ml` | 37 s, 0.3 | 18 s, 0.6 | 12 min, 1.4 | 166 s, 0.3 |
| `Extras/check_prime_gaps.ml` | 38 s, 0.3 | 18 s, 0.6 | 13 min, 1.4 | 168 s, 0.3 |
| `Extras/check_primes_in_progressions.ml` | 48 s, 0.3 | 23 s, 0.6 | 16 min, 1.3 | 204 s, 0.3 |
| `Extras/check_least_nonresidue.ml` | 48 s, 0.3 | 23 s, 0.6 | 16 min, 1.3 | 204 s, 0.3 |
| `Extras/check_miller.ml` | 49 s, 0.3 | 24 s, 0.6 | 16 min, 1.3 | 205 s, 0.3 |
| `Extras/check_prime_ideal.ml` | 48 s, 0.2 | 23 s, 0.6 | 15 min, 1.3 | 198 s, 0.3 |
| `Extras/check_lindelof_lfunctions.ml` | 47 s, 0.3 | 22 s, 0.6 | 16 min, 1.3 | 201 s, 0.3 |
| `Extras/check_quadratic_field_primes.ml` | 48 s, 0.3 | 23 s, 0.6 | 16 min, 1.3 | 204 s, 0.3 |
| `Extras/check_consecutive_fourfull.ml` | 61 s, 0.4 | 37 s, 1.0 | 21 min, 2.9 | 342 s, 0.5 |
| `Extras/check_kummer_fields.ml` | 8 s, 0.1 | 2 s, 0.1 | 103 s, 0.4 | 21 s, 0.1 |
| `Extras/check_artin.ml` | 48 s, 0.2 | 23 s, 0.6 | 16 min, 1.3 | 209 s, 0.3 |
| `Extras/check_prime_ideals_short.ml` | 50 s, 0.3 | 23 s, 0.6 | 15 min, 1.4 | 197 s, 0.3 |
| `Extras/check_least_primitive_root.ml` | 49 s, 0.3 | 24 s, 0.6 | 16 min, 1.3 | 212 s, 0.3 |
| `Extras/check_zero_counting.ml` | 37 s, 0.3 | 18 s, 0.6 | 12 min, 1.4 | 163 s, 0.3 |
| `Extras/check_franel_landau.ml` | 37 s, 0.3 | 18 s, 0.6 | 12 min, 1.4 | 166 s, 0.3 |
| `Extras/check_lfunction_zeros.ml` | 48 s, 0.3 | 23 s, 0.6 | 16 min, 1.3 | 204 s, 0.3 |
| `Extras/check_landau_gronwall.ml` | 10 s, 0.2 | 4 s, 0.2 | 160 s, 0.7 | 38 s, 0.2 |
| `Extras/check_riesz.ml` | 38 s, 0.3 | 18 s, 0.6 | 12 min, 1.4 | 163 s, 0.3 |
| `Extras/check_squarefree.ml` | 37 s, 0.3 | 18 s, 0.6 | 12 min, 1.4 | 163 s, 0.3 |
| `Extras/check_littlewood.ml` | 49 s, 0.3 | 24 s, 0.6 | 17 min, 1.3 | 214 s, 0.3 |
| `Extras/check_abc_powers.ml` | 33 s, 0.3 | 16 s, 0.6 | 11 min, 1.3 | 145 s, 0.3 |
| `Extras/check_littlewood_critical.ml` | 39 s, 0.3 | 19 s, 0.6 | 13 min, 1.4 | 171 s, 0.3 |
| `Extras/check_zero_gaps.ml` | 39 s, 0.3 | 19 s, 0.6 | 13 min, 1.4 | 169 s, 0.3 |
| `Extras/check_cramer.ml` | 38 s, 0.3 | 19 s, 0.6 | 13 min, 1.4 | 167 s, 0.3 |
| `Extras/check_hasse.ml` | 48 s, 0.2 | 22 s, 0.6 | 15 min, 1.3 | 199 s, 0.3 |
| `Extras/check_piltz.ml` | 37 s, 0.3 | 18 s, 0.6 | 12 min, 1.4 | 164 s, 0.3 |
| `Extras/check_landau.ml` | 39 s, 0.3 | 20 s, 0.6 | 12 min, 1.4 | 164 s, 0.3 |
| `Extras/check_explicit_formula.ml` | 38 s, 0.3 | 18 s, 0.6 | 13 min, 1.4 | 174 s, 0.3 |
| `Extras/check_mason_stothers.ml` | 9 s, 0.1 | 3 s, 0.1 | 127 s, 0.5 | 26 s, 0.1 |
| `Extras/check_littlewood_lfunctions.ml` | 49 s, 0.3 | 24 s, 0.6 | 16 min, 1.3 | 210 s, 0.3 |
| `Extras/check_selberg.ml` | 37 s, 0.3 | 18 s, 0.6 | 12 min, 1.4 | 168 s, 0.3 |
| `Extras/check_li_criterion.ml` | 38 s, 0.3 | 18 s, 0.6 | 12 min, 1.4 | 166 s, 0.3 |
| `Extras/check_nicolas.ml` | 38 s, 0.3 | 19 s, 0.6 | 13 min, 1.4 | 179 s, 0.3 |

Of the segments that hold HOL Light's library a quarter to a third is kept, of the segments
of the proofs themselves a half to two thirds. In the runs of
`Extras/check_abc_consequences_belyi.ml`, `Extras/check_szpiro.ml` and
`Extras/check_abc_powers.ml` the segments behind the first 48, which hold the end of the
proof of the abc conjecture and what these loads read beyond it, keep about a tenth (11, 9
and 10 per cent). In the run of `Extras/check_piltz.ml` the two segments behind the first 54,
which hold the end of the files of `RH/riemann_hypothesis.ml` and what this load reads beyond
them (21 files of HOL Light's library and eleven of `Extras/`), keep 15 per cent; in the runs
of `Extras/check_cramer.ml`, `Extras/check_landau.ml`, `Extras/check_explicit_formula.ml`,
`Extras/check_selberg.ml` and `Extras/check_nicolas.ml` the same two segments keep 42, 29,
29, 30 and 38 per cent. In the run of `Extras/check_consecutive_fourfull.ml` the eight
segments of the search (the proof of `FOURFULL_CANDIDATES`) keep 95 per cent: the pruned
segments of that run are half of its trace. Of the runs of `Extras/check_kummer_fields.ml`,
`Extras/check_landau_gronwall.ml` and `Extras/check_mason_stothers.ml`, whose loads are HOL
Light's library with five, three and two files of their own, 12, 22 and 20 per cent are kept.
In every run the replay and the link check of the pruned segments gave the headline lines of
the traced session, and the five controls, made from the pruned segments, were refused as
before. Pruned twice, the segments are the same, byte for byte (tried on `ABC/check.ml`).

Pruning through the cuts keeps what pruning a whole trace keeps. On a load that is small
enough for one trace file (HOL Light's core and one file of its library, pruned to six
theorems) one file of 50.7 MB was pruned to 2.45 MB; the same load in 28 segments (56.8 MB) to
2.82 MB; and in 59 segments, 58 of them cut inside a phrase (61.0 MB), to 2.99 MB: 4.8 to 5.0
per cent each time, and the same six headline lines from the three pruned forms.

Compressed with `zstd -19`, the pruned segments of `ABC/check.ml` are 171 MB and those of
`RH/check.ml` 277 MB (the segments as traced: 481 and 684 MB). No trace, pruned or not, comes
with this repository: the re-check is something that a reader runs, and pruning is an option
for the segments of that run.

## How to run it

From the root of this repository, in the environment in which your HOL Light runs (OCaml 5.2
or later; we used 5.4.0):

```
holtrace/run_holtrace.sh /path/to/hol-light /path/to/work ABC/check.ml
holtrace/prune_segments.sh /path/to/work ABC_check
```

The first command re-checks one load and must end with the line `GOOD END`. `ABC/check.ml` is
one of the shortest: 1 h 36 min here, the tracing session 2.5 GiB at its peak, 2.7 GB of
segments under `/path/to/work/run/ABC_check`. The second command is optional: it prunes the
segments of that run to its headline theorems and checks the pruned segments in the same
three ways (15 minutes and 1.0 GB more). `Extras/check_abc_consequences.ml` reads the files
of `ABC/check.ml` and nineteen more. `Extras/check_von_koch.ml`, `Extras/check_rh_forms.ml`,
`Extras/check_lindelof.ml`, `Extras/check_mertens.ml`, `Extras/check_prime_gaps.ml`,
`Extras/check_zero_counting.ml`, `Extras/check_franel_landau.ml`, `Extras/check_riesz.ml`,
`Extras/check_squarefree.ml`, `Extras/check_littlewood_critical.ml`,
`Extras/check_zero_gaps.ml`, `Extras/check_cramer.ml`, `Extras/check_piltz.ml`,
`Extras/check_landau.ml`, `Extras/check_explicit_formula.ml`, `Extras/check_selberg.ml`,
`Extras/check_li_criterion.ml` and `Extras/check_nicolas.ml` read the files of
`RH/riemann_hypothesis.ml`, with which `RH/check.ml` begins, and twelve, two, seven, ten,
thirteen, ten, eleven, thirteen, ten, twenty, nineteen, 34, 32, 25, 24, 36, 21 and 43 more;
the run of `Extras/check_rh_forms.ml` took 1 h 43 min.
`Extras/check_primes_in_progressions.ml`, `Extras/check_least_nonresidue.ml`,
`Extras/check_miller.ml`, `Extras/check_lindelof_lfunctions.ml`,
`Extras/check_quadratic_field_primes.ml`, `Extras/check_least_primitive_root.ml`,
`Extras/check_lfunction_zeros.ml`, `Extras/check_littlewood.ml` and
`Extras/check_littlewood_lfunctions.ml` read the files of
`RH/check.ml` but eight, in another order, and seventeen, ten, fourteen, thirteen, 22,
seventeen, fourteen, sixteen and 26 more; `Extras/check_prime_ideal.ml` and
`Extras/check_prime_ideals_short.ml` read them but eleven, and twenty and seventeen more;
`Extras/check_artin.ml` and `Extras/check_hasse.ml` read them but ten, and 37 and 38 more.
`Extras/check_consecutive_fourfull.ml` reads the files of `Extras/check_catalan.ml` and two
more. `Extras/check_abc_consequences_belyi.ml` reads the files of `ABC/check.ml` and fifteen
more; its run took 1 h 40 min. `Extras/check_szpiro.ml` reads them and 125 more; its run took
1 h 49 min. `Extras/check_abc_powers.ml` reads them but six, and 43 more. The other loads are
`RH/check.ml`, `H10/check.ml`, `H10/check_undecidability.ml`, `Extras/check_fermat.ml`,
`Extras/check_catalan.ml` and `Extras/check_mazur.ml`; the runs of the last five took 2 h to
3 h each. The thirteen runs of 2026-12-30 (`RH/check.ml` and twelve loads of `Extras/`), the
four of 2026-12-31, the thirteen of 2027-01-01 and the seven of 2027-01-02 were made beside
other loads, 35 of the 37 at low priority: they took 45 min to 5 h 00 min, which is no
measure of a run by itself; the cpu times of their sessions are in the tables below. The
shortest loads are `Extras/check_kummer_fields.ml`, `Extras/check_landau_gronwall.ml` and
`Extras/check_mason_stothers.ml`, which read HOL Light's library and five, three and two
files of their own: 46 min, 37 min and 32 min of cpu for their traced
loads. A check file must be named; `Beal/check.ml` and `check.ml` are refused (above).

## Files

- `run_holtrace.sh HOL_LIGHT_DIR WORK_DIR CHECK_FILE` (run from the repository root) does
  everything for one load. `CHECK_FILE` is one of `RH/check.ml`, `ABC/check.ml`,
  `H10/check.ml`, `H10/check_undecidability.ml`, `Extras/check_fermat.ml`,
  `Extras/check_catalan.ml`, `Extras/check_abc_consequences.ml`, `Extras/check_mazur.ml`,
  `Extras/check_von_koch.ml`, `Extras/check_rh_forms.ml`,
  `Extras/check_abc_consequences_belyi.ml`, `Extras/check_szpiro.ml`,
  `Extras/check_lindelof.ml`, `Extras/check_mertens.ml`, `Extras/check_prime_gaps.ml`,
  `Extras/check_primes_in_progressions.ml`, `Extras/check_least_nonresidue.ml`,
  `Extras/check_miller.ml`, `Extras/check_prime_ideal.ml`,
  `Extras/check_lindelof_lfunctions.ml`, `Extras/check_quadratic_field_primes.ml`,
  `Extras/check_consecutive_fourfull.ml`, `Extras/check_kummer_fields.ml`,
  `Extras/check_artin.ml`, `Extras/check_prime_ideals_short.ml`,
  `Extras/check_least_primitive_root.ml`, `Extras/check_zero_counting.ml`,
  `Extras/check_franel_landau.ml`, `Extras/check_lfunction_zeros.ml`,
  `Extras/check_landau_gronwall.ml`, `Extras/check_riesz.ml`, `Extras/check_squarefree.ml`,
  `Extras/check_littlewood.ml`, `Extras/check_abc_powers.ml`,
  `Extras/check_littlewood_critical.ml`, `Extras/check_zero_gaps.ml`,
  `Extras/check_cramer.ml`, `Extras/check_hasse.ml`, `Extras/check_piltz.ml`,
  `Extras/check_landau.ml`, `Extras/check_explicit_formula.ml`,
  `Extras/check_mason_stothers.ml`, `Extras/check_littlewood_lfunctions.ml`,
  `Extras/check_selberg.ml`, `Extras/check_li_criterion.ml` and `Extras/check_nicolas.ml`;
  there is no default. `Beal/check.ml` and `check.ml` are refused with a message (the variable
  `HT_BEAL_SEARCHES=yes` lifts the refusal for whoever means to try). The script:
  1. downloads HOLTrace 20261122, checks its SHA-256 and builds the C checker;
  2. makes two copies of your HOL Light under `WORK_DIR` and installs HOLTrace into them: one
     with the tracer with cuts and the loader, for tracing; one plain, for the replay (your
     HOL Light is not modified). The kernel file is unchanged in both;
  3. only with `HT_HASHTT=1`: installs the tracing copy with HOLTrace's `hashtt` patch of the
     kernel, and makes a copy of the files of this repository in which the patterns on the
     constructors of types, terms and theorems are rewritten as that patch rewrites them in
     HOL Light (511 lines in 50 files; the repository is not modified);
  4. reads the names of the headline theorems off the check file, starts the traced load,
     and beside it the C checker and the replay, which follow the tracer segment by segment;
  5. runs the link check;
  6. compares the three files of the headline lines, prints the results and ends with the
     line `GOOD END` and exit status 0 if every check accepted.

  Steps 1 to 3 are done once for a `WORK_DIR`; every load has its segments and logs in
  `WORK_DIR/run/NAME` (`ABC_check` for `ABC/check.ml`, and so on). To run several loads at the
  same time, set the directory up first (`SETUP_ONLY=1`) and then start them. Variables:
  `HT_SEGMENT_MB` (50), `HT_HARD_MB` (three times that), `HT_HASHTT` (1: the patched kernel),
  `HT_JOBS` (processes of the link check, 4), `HOLTRACE_TARBALL` (a local copy of the HOLTrace
  package), `HT_HEADLINES` (other names than those of the check file), `HT_RUN_NAME`,
  `SETUP_ONLY`, and for a short trial
  `HT_FILES=N`: the load ends when N files behind HOL Light's core are done. A trial does not
  reach the headline theorems; its replay compares every named theorem of the traced session
  with the restored one.
- `holtrace_save_cut.ml`: the tracer with cuts, the file of the Fermat repository, unchanged.
  Its head lists what is changed in HOLTrace's tracer and why.
- `holtrace_loader.ml`: the file loader of the tracing session, with the cut check behind
  every phrase. It prints no values of the phrases, as a load from `init.ml` prints none.
- `trace_load.ml`: the tracing session. It loads the check file itself, as `init.ml` of this
  repository does, so the session prints what every load prints.
- `statement_digest.ml`: the digests (SHA-256 in OCaml; the digest of a term as `seglink.py`
  defines it; the digest with the definitions), read by both sessions.
- `replay_segments.ml`: the replay session. `core_statements.txt`: the statements that it
  parses in the plain core.
- `seglink.py`: the link check.
- `plain_tracer.py`: makes the tracer for the unchanged kernel from `holtrace_save_cut.ml`.
  `hashtt_copy.py`: the copy of step 3.
- `untraced_statements.sh WORK_DIR CHECK_FILE`, `untraced_statements.ml`: the headline lines
  from a load without the tracer (optional; an ordinary load in time and memory).
- `prune_segments.sh WORK_DIR RUN_NAME`, `prune_segments.py`: the segments of a finished run
  pruned to its headline theorems, and the three checks on the pruned segments (optional;
  above). The pruned segments and their logs are in `WORK_DIR/run/RUN_NAME/pruned`.
- `results_table.py RUN_DIR`: the tables below, for any run.
- `controls.sh WORK_DIR RUN_NAME`, `make_controls.py`: the five controls (below) on the
  segments of a finished run.

The replay, the C checker and the link check can also be run by hand on any list of segments,
in order (`RUN` is `WORK_DIR/run/NAME`):

```
cd RUN/empty
HOLLIGHT_DIR=WORK_DIR/hol-light-replay HT_TRACES="SEGMENT1 SEGMENT2 ..." \
  HT_HEADLINES="NAME1 NAME2 ..." HT_STATEMENTS_OUT=FILE \
  WORK_DIR/hol-light-replay/ocaml-hol -init RUN/replay_init.ml \
  -I WORK_DIR/hol-light-replay < /dev/null
WORK_DIR/holtrace-20261122/holtrace-verify < SEGMENT
python3 -I holtrace/seglink.py --headlines "NAME1 NAME2 ..." --statements FILE \
  --top-file FILE SEGMENT1 SEGMENT2 ...
```

## Requirements and resources

- A built HOL Light at commit `c5a0d88b2` or later, with its toplevel `ocaml-hol`, and OCaml 5.2
  or later (the tracer with cuts uses `Dynarray` and `Weak` of its standard library). THE RE-CHECK
  WAS MADE WITH OCaml 5.4.0 (HOL Light `c5a0d88b2`, camlp5 8.04.00, zarith 1.14); the loads of the
  main README were timed with OCaml 4.14.1. With 5.4.0 every check file prints, with tracing and
  without, the lines that it prints with 4.14.1. Run the script in the environment in which your
  HOL Light runs (its opam switch).
- gcc, make, python3, tar, curl and sha256sum (we used gcc 13.3 and Python 3.12). The scripts
  read `/proc` for their memory figures and for a compaction alarm of the tracing session; we
  ran them on Linux only.
- If the C checker does not build as it is, the script builds it with `-std=gnu17` (newer
  compilers), and without libseccomp it builds it without its sandbox; the sandbox changes no
  verdict. (Our runs had no libseccomp: the checker ran without its sandbox.)
- Each session starts HOL Light with `ocaml-hol -init`, not through `hol.sh`: the file that
  `-init` names reads `hol.ml` and then the script of the session, as `init.ml` of this
  repository does, so the load is no phrase of the toplevel's loop and needs much less memory.
  `HOLLIGHT_USE_MODULE` is unset for the sessions, so that the sources of the copies are
  loaded. The scripts that a session reads are copied into its run directory first.
- Tracing cannot be combined with checkpointing: the tracing session starts from HOL Light's
  sources and must run to its end. A run cannot be resumed.
- Measured in our runs (each session uses one core; the traced load, the replay and the C
  checker of a run work at the same time; the load without tracing is the one that
  `untraced_statements.sh` makes). The cpu time:

| check file | load without tracing | traced load | replay | C checker | link check |
| --- | --- | --- | --- | --- | --- |
| `RH/check.ml` | 1 h 13 min | 2 h 35 min | 36 min | 59 s | 514 s |
| `ABC/check.ml` | 35 min | 1 h 30 min | 25 min | 42 s | 363 s |
| `H10/check.ml` | 1 h 15 min | 2 h 33 min | 1 h 08 min | 60 s | 509 s |
| `H10/check_undecidability.ml` | 1 h 16 min | 2 h 38 min | 1 h 07 min | 61 s | 515 s |
| `Extras/check_fermat.ml` | 56 min | 1 h 56 min | 33 min | 51 s | 451 s |
| `Extras/check_catalan.ml` | 58 min | 2 h 08 min | 36 min | 56 s | 484 s |
| `Extras/check_abc_consequences.ml` | 35 min | 1 h 31 min | 25 min | 43 s | 363 s |
| `Extras/check_mazur.ml` | 1 h 13 min | 2 h 27 min | 1 h 06 min | 59 s | 507 s |
| `Extras/check_von_koch.ml` | 44 min | 1 h 40 min | 27 min | 46 s | 406 s |
| `Extras/check_rh_forms.ml` | 43 min | 1 h 41 min | 27 min | 46 s | 402 s |
| `Extras/check_abc_consequences_belyi.ml` | 40 min | 1 h 38 min | 28 min | 44 s | 387 s |
| `Extras/check_szpiro.ml` | 47 min | 1 h 47 min | 28 min | 47 s | 402 s |
| `Extras/check_lindelof.ml` | 44 min | 1 h 51 min | 28 min | 49 s | 408 s |
| `Extras/check_mertens.ml` | 44 min | 1 h 43 min | 28 min | 47 s | 407 s |
| `Extras/check_prime_gaps.ml` | 46 min | 1 h 50 min | 28 min | 48 s | 411 s |
| `Extras/check_primes_in_progressions.ml` | 1 h 14 min | 2 h 28 min | 36 min | 58 s | 490 s |
| `Extras/check_least_nonresidue.ml` | 1 h 13 min | 2 h 27 min | 36 min | 58 s | 495 s |
| `Extras/check_miller.ml` | 1 h 14 min | 2 h 29 min | 36 min | 58 s | 489 s |
| `Extras/check_prime_ideal.ml` | 1 h 02 min | 2 h 23 min | 35 min | 60 s | 490 s |
| `Extras/check_lindelof_lfunctions.ml` | 1 h 13 min | 2 h 27 min | 36 min | 58 s | 484 s |
| `Extras/check_quadratic_field_primes.ml` | 1 h 15 min | 2 h 28 min | 36 min | 58 s | 492 s |
| `Extras/check_consecutive_fourfull.ml` | 1 h 05 min | 2 h 41 min | 44 min | 75 s | 10 min |
| `Extras/check_kummer_fields.ml` | 18 min | 46 min | 11 min | 20 s | 162 s |
| `Extras/check_artin.ml` | 1 h 05 min | 2 h 21 min | 35 min | 59 s | 495 s |
| `Extras/check_prime_ideals_short.ml` | 1 h 14 min | 2 h 35 min | 36 min | 59 s | 489 s |
| `Extras/check_least_primitive_root.ml` | 1 h 15 min | 2 h 29 min | 36 min | 58 s | 497 s |
| `Extras/check_zero_counting.ml` | 46 min | 1 h 45 min | 28 min | 47 s | 415 s |
| `Extras/check_franel_landau.ml` | 44 min | 1 h 44 min | 28 min | 47 s | 404 s |
| `Extras/check_lfunction_zeros.ml` | 1 h 16 min | 2 h 30 min | 36 min | 59 s | 491 s |
| `Extras/check_landau_gronwall.ml` | 13 min | 37 min | 10 min | 19 s | 162 s |
| `Extras/check_riesz.ml` | 46 min | 1 h 47 min | 28 min | 48 s | 408 s |
| `Extras/check_squarefree.ml` | 44 min | 1 h 43 min | 28 min | 47 s | 407 s |
| `Extras/check_littlewood.ml` | 1 h 14 min | 2 h 26 min | 36 min | 58 s | 494 s |
| `Extras/check_abc_powers.ml` | 44 min | 1 h 46 min | 29 min | 47 s | 399 s |
| `Extras/check_littlewood_critical.ml` | 47 min | 1 h 51 min | 28 min | 48 s | 416 s |
| `Extras/check_zero_gaps.ml` | 48 min | 1 h 51 min | 29 min | 48 s | 410 s |
| `Extras/check_cramer.ml` | 46 min | 1 h 49 min | 29 min | 48 s | 411 s |
| `Extras/check_hasse.ml` | 1 h 05 min | 2 h 22 min | 35 min | 59 s | 496 s |
| `Extras/check_piltz.ml` | 49 min | 1 h 52 min | 29 min | 48 s | 415 s |
| `Extras/check_landau.ml` | 48 min | 1 h 52 min | 29 min | 49 s | 410 s |
| `Extras/check_explicit_formula.ml` | 48 min | 1 h 52 min | 28 min | 48 s | 407 s |
| `Extras/check_mason_stothers.ml` | 12 min | 32 min | 534 s | 15 s | 123 s |
| `Extras/check_littlewood_lfunctions.ml` | 1 h 16 min | 2 h 36 min | 37 min | 59 s | 505 s |
| `Extras/check_selberg.ml` | 47 min | 1 h 50 min | 28 min | 48 s | 411 s |
| `Extras/check_li_criterion.ml` | 45 min | 1 h 47 min | 28 min | 48 s | 409 s |
| `Extras/check_nicolas.ml` | 47 min | 1 h 50 min | 29 min | 48 s | 416 s |
| all 46 | 41 h 43 min | 91 h 49 min | 25 h 08 min | 38 min | 5 h 29 min |
| `Beal/check.ml` | 2 h 58 min | NOT RE-CHECKED | | | |

  The peak memory:

| check file | load without tracing | traced load | replay | C checker | link check |
| --- | --- | --- | --- | --- | --- |
| `RH/check.ml` | 1.5 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `ABC/check.ml` | 1.1 GiB | 2.5 GiB | 1.8 GiB | 0.7 GiB | 0.4 GiB |
| `H10/check.ml` | 1.5 GiB | 2.4 GiB | 1.6 GiB | 0.6 GiB | 0.3 GiB |
| `H10/check_undecidability.ml` | 1.5 GiB | 2.4 GiB | 1.6 GiB | 0.6 GiB | 0.3 GiB |
| `Extras/check_fermat.ml` | 1.5 GiB | 3.0 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_catalan.ml` | 1.5 GiB | 3.5 GiB | 2.3 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_abc_consequences.ml` | 1.2 GiB | 2.6 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_mazur.ml` | 1.5 GiB | 2.4 GiB | 1.6 GiB | 0.6 GiB | 0.3 GiB |
| `Extras/check_von_koch.ml` | 1.3 GiB | 3.0 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_rh_forms.ml` | 1.2 GiB | 2.8 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_abc_consequences_belyi.ml` | 1.2 GiB | 2.6 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_szpiro.ml` | 1.2 GiB | 2.7 GiB | 1.8 GiB | 0.7 GiB | 0.4 GiB |
| `Extras/check_lindelof.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_mertens.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_prime_gaps.ml` | 1.3 GiB | 3.0 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_primes_in_progressions.ml` | 1.5 GiB | 2.8 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_least_nonresidue.ml` | 1.5 GiB | 2.7 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_miller.ml` | 1.5 GiB | 2.8 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_prime_ideal.ml` | 1.6 GiB | 2.6 GiB | 1.8 GiB | 0.6 GiB | 0.3 GiB |
| `Extras/check_lindelof_lfunctions.ml` | 1.5 GiB | 2.7 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_quadratic_field_primes.ml` | 1.5 GiB | 2.7 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_consecutive_fourfull.ml` | 1.5 GiB | 3.7 GiB | 3.1 GiB | 1.0 GiB | 0.5 GiB |
| `Extras/check_kummer_fields.ml` | 1.3 GiB | 2.1 GiB | 1.2 GiB | 0.4 GiB | 0.2 GiB |
| `Extras/check_artin.ml` | 1.6 GiB | 2.6 GiB | 1.8 GiB | 0.6 GiB | 0.3 GiB |
| `Extras/check_prime_ideals_short.ml` | 1.5 GiB | 2.9 GiB | 2.1 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_least_primitive_root.ml` | 1.6 GiB | 2.7 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_zero_counting.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_franel_landau.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_lfunction_zeros.ml` | 1.5 GiB | 2.7 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_landau_gronwall.ml` | 1.2 GiB | 2.0 GiB | 1.3 GiB | 0.4 GiB | 0.2 GiB |
| `Extras/check_riesz.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_squarefree.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_littlewood.ml` | 1.5 GiB | 2.7 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_abc_powers.ml` | 1.4 GiB | 2.6 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_littlewood_critical.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_zero_gaps.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_cramer.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_hasse.ml` | 1.7 GiB | 2.7 GiB | 1.8 GiB | 0.6 GiB | 0.3 GiB |
| `Extras/check_piltz.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_landau.ml` | 1.3 GiB | 3.0 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_explicit_formula.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_mason_stothers.ml` | 1.2 GiB | 2.0 GiB | 1.2 GiB | 0.4 GiB | 0.2 GiB |
| `Extras/check_littlewood_lfunctions.ml` | 1.5 GiB | 2.8 GiB | 1.8 GiB | 0.7 GiB | 0.3 GiB |
| `Extras/check_selberg.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_li_criterion.ml` | 1.3 GiB | 3.0 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Extras/check_nicolas.ml` | 1.3 GiB | 2.9 GiB | 2.0 GiB | 0.9 GiB | 0.4 GiB |
| `Beal/check.ml` | 6.7 GiB | NOT RE-CHECKED | | | |

- The memory of a run does not grow with the length of the load. The tracing session needs
  what the load needs by itself and the tracer's tables of one segment; the replay holds the
  objects of two segments and every theorem that the segments so far have named for later
  ones; the C checker reads one segment. Larger segments need more in all three. We first ran
  `ABC/check.ml` as the Fermat repository runs its load, in segments of 300 MB and with the
  patched kernel: the three processes peaked at 6.5, 6.0 and 2.1 GiB. With segments of 50 MB
  (and the unchanged kernel) they peak at 2.6, 1.8 and 0.7 GiB, for 8 per cent more bytes of
  trace and 13 per cent more time in the replay.
- Tracing costs the load about once more: the traced load takes 2.0 to 2.7 times the cpu time
  of the load without tracing; the replay takes a quarter to a half of the traced load.
- Disk: the segments of a run stay in its run directory (their sizes are in the next
  section); the pruned segments, if they are made, add 12 to 50 per cent. `WORK_DIR` itself
  (HOLTrace and two copies of HOL Light) has 220 MB.
- A trial before a whole run, HOL Light's core and the first 33 files of a load,
  `HT_FILES=33 holtrace/run_holtrace.sh HOL_LIGHT_DIR WORK_DIR ABC/check.ml`, took 31 minutes
  here (with `HT_SEGMENT_MB=150`: 6 segments, 885 MB; the three processes peaked at 3.8, 3.1
  and 1.0 GiB).

## Results of our runs

HOL Light commit `c5a0d88b2`, OCaml 5.4.0, HOLTrace 20261122; the runs of `ABC/check.ml`,
`H10/check.ml` and `H10/check_undecidability.ml` on 2026-12-27, of `Extras/check_fermat.ml`
and `Extras/check_catalan.ml` on 2026-12-28, of `Extras/check_mazur.ml`,
`Extras/check_rh_forms.ml`, `Extras/check_abc_consequences_belyi.ml` and
`Extras/check_szpiro.ml` on 2026-12-29, of `Extras/check_von_koch.ml`,
`Extras/check_zero_counting.ml`, `Extras/check_squarefree.ml` and
`Extras/check_littlewood.ml` on 2026-12-31, of `Extras/check_prime_gaps.ml`,
`Extras/check_kummer_fields.ml`, `Extras/check_artin.ml`, `Extras/check_lfunction_zeros.ml`,
`Extras/check_riesz.ml`, `Extras/check_littlewood_critical.ml`, `Extras/check_zero_gaps.ml`,
`Extras/check_hasse.ml`, `Extras/check_piltz.ml`, `Extras/check_landau.ml`,
`Extras/check_explicit_formula.ml`, `Extras/check_mason_stothers.ml` and
`Extras/check_littlewood_lfunctions.ml` on 2027-01-01 (those of
`Extras/check_lfunction_zeros.ml` and `Extras/check_littlewood_lfunctions.ml` ended on
2027-01-02), of `Extras/check_abc_consequences.ml`, `Extras/check_landau_gronwall.ml`,
`Extras/check_abc_powers.ml`, `Extras/check_cramer.ml`, `Extras/check_selberg.ml`,
`Extras/check_li_criterion.ml` and `Extras/check_nicolas.ml` on 2027-01-02, and the thirteen
others on 2026-12-30; the kernel file unchanged; segments of 50 MB. Each line is one run of
`run_holtrace.sh` with its check file; the 46 runs ended with `GOOD END`. The run of
`Extras/check_catalan.ml` cut one segment inside a phrase, the proof of `CATALAN_CONJ_EVAL`
(above): it has 152 MB. The run of `Extras/check_consecutive_fourfull.ml` cut nine: one
inside that proof and eight inside the proof of `FOURFULL_CANDIDATES` (above); they have
150 MB each. No other run cut a segment inside a phrase: the largest segment of the other
runs has 131 MB. (Two of them were made while the limit for such a cut stood at 600 MB in the
script instead of 150; neither limit was reached.) The inferences are the count of the C
checker. The run of `H10/check_undecidability.ml` had the eleven headline theorems of
`H10/check.ml` among its names (`HT_HEADLINES`): its load contains that load. The run of
`Extras/check_szpiro.ml` had among its names the 16 definitions that its check file prints
under its two theorems (the script takes every line `"NAME",NAME` of a check file): its 18
lines are those of the two theorems and of the theorems of the 16 definitions. A second run
of `ABC/check.ml`, in a new work directory and from a fresh copy of the repository as it
stood before `Extras/` (of the scripts only the list of the loads and a comment in
`run_holtrace.sh` and seventeen statements in `core_statements.txt` have changed since),
wrote the same 49 segments, byte for byte, and ended with `GOOD END`; so did the pruning of
its segments, with the same pruned segments. A second run of `Extras/check_catalan.ml`, in a
new work directory and from a fresh copy of the repository as it stood before the last forty
loads (of the scripts only the list of the loads and a comment in
`run_holtrace.sh` and fifteen statements in `core_statements.txt` have changed since), wrote
the same 66 segments, byte for byte, and ended with `GOOD END`.

| check file | headline theorems | segments | trace | inferences |
| --- | --- | --- | --- | --- |
| `RH/check.ml` | 67 | 67 | 3.70 GB | 122,920,193 |
| `ABC/check.ml` | 6 | 49 | 2.68 GB | 87,911,940 |
| `H10/check.ml` | 11 | 72 | 3.85 GB | 128,107,886 |
| `H10/check_undecidability.ml` | 14 | 72 | 3.89 GB | 129,344,467 |
| `Extras/check_fermat.ml` | 1 | 62 | 3.39 GB | 112,461,197 |
| `Extras/check_catalan.ml` | 2 | 66 | 3.65 GB | 119,314,588 |
| `Extras/check_abc_consequences.ml` | 20 | 50 | 2.71 GB | 88,795,170 |
| `Extras/check_mazur.ml` | 2 | 72 | 3.85 GB | 128,129,359 |
| `Extras/check_von_koch.ml` | 10 | 55 | 3.04 GB | 100,313,169 |
| `Extras/check_rh_forms.ml` | 5 | 55 | 3.02 GB | 99,622,932 |
| `Extras/check_abc_consequences_belyi.ml` | 4 | 53 | 2.87 GB | 94,822,909 |
| `Extras/check_szpiro.ml` | 18 | 55 | 3.00 GB | 98,766,328 |
| `Extras/check_lindelof.ml` | 5 | 55 | 3.04 GB | 100,178,522 |
| `Extras/check_mertens.ml` | 9 | 55 | 3.04 GB | 100,201,701 |
| `Extras/check_prime_gaps.ml` | 5 | 55 | 3.04 GB | 100,363,023 |
| `Extras/check_primes_in_progressions.ml` | 5 | 68 | 3.70 GB | 123,349,019 |
| `Extras/check_least_nonresidue.ml` | 2 | 68 | 3.69 GB | 122,876,002 |
| `Extras/check_miller.ml` | 4 | 68 | 3.70 GB | 123,113,950 |
| `Extras/check_prime_ideal.ml` | 9 | 68 | 3.69 GB | 123,103,947 |
| `Extras/check_lindelof_lfunctions.ml` | 8 | 68 | 3.69 GB | 122,916,399 |
| `Extras/check_quadratic_field_primes.ml` | 8 | 68 | 3.71 GB | 123,571,334 |
| `Extras/check_consecutive_fourfull.ml` | 2 | 73 | 4.82 GB | 149,358,298 |
| `Extras/check_kummer_fields.ml` | 11 | 24 | 1.22 GB | 44,862,583 |
| `Extras/check_artin.ml` | 10 | 69 | 3.72 GB | 124,202,213 |
| `Extras/check_prime_ideals_short.ml` | 6 | 68 | 3.72 GB | 123,716,317 |
| `Extras/check_least_primitive_root.ml` | 3 | 68 | 3.71 GB | 123,459,919 |
| `Extras/check_zero_counting.ml` | 7 | 55 | 3.04 GB | 100,346,685 |
| `Extras/check_franel_landau.ml` | 4 | 55 | 3.04 GB | 100,287,644 |
| `Extras/check_lfunction_zeros.ml` | 4 | 68 | 3.69 GB | 123,028,038 |
| `Extras/check_landau_gronwall.ml` | 3 | 24 | 1.20 GB | 41,228,190 |
| `Extras/check_riesz.ml` | 6 | 55 | 3.04 GB | 100,282,025 |
| `Extras/check_squarefree.ml` | 5 | 55 | 3.04 GB | 100,235,284 |
| `Extras/check_littlewood.ml` | 6 | 68 | 3.70 GB | 123,110,406 |
| `Extras/check_abc_powers.ml` | 11 | 54 | 2.95 GB | 97,673,444 |
| `Extras/check_littlewood_critical.ml` | 10 | 55 | 3.06 GB | 100,898,571 |
| `Extras/check_zero_gaps.ml` | 5 | 56 | 3.06 GB | 101,014,962 |
| `Extras/check_cramer.ml` | 3 | 56 | 3.07 GB | 101,624,438 |
| `Extras/check_hasse.ml` | 4 | 69 | 3.73 GB | 124,254,552 |
| `Extras/check_piltz.ml` | 2 | 56 | 3.09 GB | 102,306,236 |
| `Extras/check_landau.ml` | 3 | 56 | 3.06 GB | 101,220,107 |
| `Extras/check_explicit_formula.ml` | 1 | 56 | 3.06 GB | 101,232,957 |
| `Extras/check_mason_stothers.ml` | 2 | 18 | 0.91 GB | 33,832,027 |
| `Extras/check_littlewood_lfunctions.ml` | 9 | 68 | 3.71 GB | 123,656,254 |
| `Extras/check_selberg.ml` | 7 | 56 | 3.08 GB | 101,739,003 |
| `Extras/check_li_criterion.ml` | 9 | 55 | 3.05 GB | 100,747,272 |
| `Extras/check_nicolas.ml` | 2 | 56 | 3.09 GB | 102,222,294 |
| all 46 | 350 | 2,694 | 147.80 GB | 4,896,723,754 |
| `Beal/check.ml` | 3 | NOT RE-CHECKED | | |

The 350 lines of the 46 runs are 338 different theorems (the 11 of `H10/check.ml` are among
the 14 of `H10/check_undecidability.ml`, and `MERTENS_THIRD` is one of the 10 of
`Extras/check_von_koch.ml` and one of the 3 of `Extras/check_landau_gronwall.ml`): 319 of the
322 that the joint load `check.ml` prints, the 3 that `H10/check_undecidability.ml` alone
prints, and the 16 definitions that `Extras/check_szpiro.ml` prints under its two theorems.
The joint load is not traced: it loads `Beal/check.ml`.

The directory `results/` has for every run: `NAME.md`, the tables of `results_table.py`
(the segments with the counts of the C checker, the links between them, the headline
theorems, the last lines of the replay); `NAME.statements.tsv`, the lines of the headline
theorems with their two digests in full; `NAME.printed.txt`, what the check file printed in
the traced session; `NAME.top.txt`, the headline statements with all types and every
definition under them, as the link check wrote them out. The lines of `NAME.statements.tsv`
depend on nothing but the statements and their definitions: a run of yours must give the same
lines.

### `Beal/check.ml` is not re-checked: the numbers

The three headline theorems of `Beal/check.ml` (`BEAL_CONJECTURE`, `BEAL_FERMAT`,
`BEAL_SPECTRAL_INEQUALITY`) have no re-check by HOLTrace. What we measured:

- The load up to the pair searches traces like the other loads: 65 segments and 4.7 GB in 2 h
  26 min (61 segments of ordinary proofs, of which the first 34 are the first 34 of the run
  of `Extras/check_fermat.ml`, then four segments of the first, small searches).
- The pair searches (`Beal/beal_pair_search_*.ml`, 18 files) take 1 h 36 min of the 2 h 58 min
  of the load without tracing. They are proofs by inference: 1,383 million leaves, each a cut
  of two primitive inferences on theorems that carry 10 to 40 hypotheses (some more than a
  hundred); one row of the largest search is about a quarter of a million inferences, and
  that search has 36,168 rows. A theorem line of a trace lists the hypotheses; a cut of the
  trace must name every living theorem with hypotheses in the discharged form, level by
  level; and every segment takes up again the lemmas that it uses, of which the searches
  keep several hundred thousand.
- We traced the load into the first of the twelve large pieces of the largest search, with
  cuts inside a phrase at 600 MB, and stopped it there: 28 segments and 24 GB in 4 h 49 min
  for what we estimate as a sixth of that piece, 1.4 GB of trace and 17 minutes for every
  million leaves. At that rate the searches are 2 TB and 16 days of tracing.
- A change of 29 lines in `Beal/beal_pair_search_tools.ml` (it is not in this repository)
  lets a cut find fewer living theorems. A second run, with it, was cut at the same places
  of the search: its first 13 segments of the piece have 18 per cent fewer bytes than those
  of the first run and took 25 per cent less time (1.6 TB and 12 days at that rate). In a
  session of their own, in larger segments, rows of this search needed a quarter fewer bytes
  and a third less time with the change (1.3 to 1.5 TB and 9 days, if that held).
- The replay keeps every theorem that a segment names until the end of the run. In that run
  its table grew by 137,000 theorems and 0.4 GB with every segment: it would not finish.
- Pruning does not help here: the searches need nearly all that they prove (a segment of
  rows pruned to what it proves keeps 90 per cent).

So the re-check of `Beal/check.ml` is left out, and `run_holtrace.sh` refuses that check file.

### The run of `ABC/check.ml`, as an example

The traced session made 656 file loads behind HOL Light's core, to a depth of 22, and wrote 49
segments: 2.68 GB, 87,911,940 inferences. No segment was cut inside a phrase. The C checker
accepted every segment (49 of 49). The tables of all segments (bytes, lines, types, terms and
inferences as the C checker counts them; the links between the segments) are in
`results/ABC_check.md`.

The replay restored the 49 segments in order, in one session of the replay copy that had loaded
HOL Light's core. No axiom was created. Every axiom line was matched with one of the three
axioms of HOL Light (55 lines) or answered by a theorem restored from an earlier segment
(113,624 lines): the segments named 167,073 theorems for later segments, of 302,697 that were
alive in the traced session at their cuts (the others had entered their segment as axiom lines
or by definitions). Over all segments the replay matched 19,391 definitions of constants and
946 of types with what the session had, and made 3,716 and 72 new ones.

The headline theorems, with the first twelve digits of their two digests and the numbers of the
constants and types that have a definition under the statement:

| theorem | sha256 of the statement | sha256 with the definitions | constants | types |
| --- | --- | --- | --- | --- |
| `ABC_MAIN_COPRIME` | `36a8dfbacda4..` | `1a3187fb6084..` | 60 | 6 |
| `ABC_ABC_VARIANTS_LT_CONSTANT_MUL` | `fc9c134e946a..` | `9dd8e4c50a96..` | 144 | 14 |
| `ABC_MAIN_BOUND` | `e5d70742e810..` | `98538cdd6c18..` | 131 | 13 |
| `ABC_ABC` | `fdf0e1756ed8..` | `5884280103f2..` | 144 | 14 |
| `ABC_MAIN_QUALITY_BOUND` | `32c3d4fa7eda..` | `f601d9ec1706..` | 133 | 13 |
| `ABC_ABC_VARIANTS_QUALITY` | `17554162a2e0..` | `5a45a92e9e0c..` | 145 | 14 |

The traced session, the replay and the link check wrote the same 6 lines, and so did the load
without tracing (`untraced_statements.sh`). At the end the replay printed

```
CORE-STATEMENT ABC_MAIN_COPRIME hypotheses=0 statement_equal=true statement_aconv=true
HEADLINES listed=6 same=6 different=0 missing=0 with_hypotheses=0 lines_of_the_traced_session=6
    over_the_core=1 core_statements=1 core_different=0
AXIOM exists f. ONE_ONE f /\ ~ONTO f
AXIOM forall P x. P x ==> P ((@) P)
AXIOM forall t. (\x. t x) = t
REPLAY-DONE ok=true segments=49 axioms=3 definitions=3979 typedef_thms=182 headlines_ok=true
    cpu=1513.5 rss_kb=792752 hwm_kb=1858888
```

The link check accepted the 49 segments and wrote the 6 statements and the 147 definitions of
constants and 14 of types under them to `top.txt` (`results/ABC_check.top.txt`):

```
LINK-OK segments=49 constants=3979 types=91 statements_named=161515
    axioms_of_HOL_Light_met=ETA_AX,INFINITY_AX,SELECT_AX
```

What the check file printed in the traced session (`results/ABC_check.printed.txt`, 64 lines)
is, line for line, what it prints in a load without HOLTrace: the theorems as the main README
shows them, `hypotheses of the theorem: 0` under each, and the three axioms.

Two sessions that do the same work write the same segments, byte for byte. The runs of
`RH/check.ml`, `ABC/check.ml` and `Extras/check_fermat.ml` read the same files first (HOL
Light's library and the common foundation), and their first 30 segments (1.57 GB) are the
same files; the runs for `H10` share the first 18 (0.91 GB, the library) with them, and the
first 71 segments of the two runs for `H10` are the same files. The run of
`Extras/check_catalan.ml` shares its first 34 segments (1.77 GB) with the run of
`Extras/check_fermat.ml`. The run of `Extras/check_abc_consequences.ml` shares its first 48
segments (2.64 GB) with the run of `ABC/check.ml`: all but its last two. The run of
`Extras/check_mazur.ml` shares its first 71 (3.85 GB) with the run of `H10/check.ml`: all but
the last. The runs of `Extras/check_von_koch.ml`, `Extras/check_rh_forms.ml`,
`Extras/check_lindelof.ml`, `Extras/check_mertens.ml`, `Extras/check_prime_gaps.ml`,
`Extras/check_zero_counting.ml`, `Extras/check_franel_landau.ml`, `Extras/check_riesz.ml`,
`Extras/check_squarefree.ml`, `Extras/check_littlewood_critical.ml` and
`Extras/check_li_criterion.ml` share their first 54 segments (3.01 GB) with the run of
`RH/check.ml` and with each other: all but their last. The
runs of `Extras/check_prime_ideals_short.ml`, `Extras/check_zero_gaps.ml`,
`Extras/check_cramer.ml`, `Extras/check_piltz.ml`, `Extras/check_landau.ml`,
`Extras/check_explicit_formula.ml`, `Extras/check_selberg.ml` and `Extras/check_nicolas.ml`
share these 54 too, and those of `Extras/check_explicit_formula.ml` and
`Extras/check_selberg.ml` their first 55 (3.06 GB). The runs of
`Extras/check_primes_in_progressions.ml`, `Extras/check_least_nonresidue.ml`,
`Extras/check_miller.ml`, `Extras/check_lindelof_lfunctions.ml`,
`Extras/check_quadratic_field_primes.ml`, `Extras/check_least_primitive_root.ml`,
`Extras/check_lfunction_zeros.ml`, `Extras/check_littlewood.ml` and
`Extras/check_littlewood_lfunctions.ml` read the files of
`RH/check.ml` in another order behind the common foundation: they share their first 30
segments (1.57 GB) with its run, and their first 67 (3.67 GB) with each other: all but their
last. The run of `Extras/check_prime_ideal.ml` shares the first 30 with them, and its first
67 (3.66 GB) with the runs of `Extras/check_artin.ml` and `Extras/check_hasse.ml`, which
share their first 68 (3.71 GB) with each other: all but their last. The runs of
`Extras/check_kummer_fields.ml` and `Extras/check_landau_gronwall.ml` share their first
segment (0.05 GB) with each other and no segment with another run: both loads begin with the
same file of HOL Light's library behind its core, and then each goes its own way. The run of
`Extras/check_mason_stothers.ml` shares no segment with another run: its load begins with
another file of the library. The run of `Extras/check_consecutive_fourfull.ml` shares its
first 61 segments (3.35 GB) with the run of `Extras/check_fermat.ml`: all but the last of
that run. The runs of `Extras/check_abc_consequences_belyi.ml` and `Extras/check_szpiro.ml`
share their first 48 segments (2.64 GB) with the runs of `ABC/check.ml` and of
`Extras/check_abc_consequences.ml`, and with each other. The run of
`Extras/check_abc_powers.ml` shares its first 30 segments (1.57 GB) with the run of
`ABC/check.ml`, and eleven later segments of that run are segments of the same number of this
one too (41 of its 49 in all, 2.20 GB).

## The controls that are refused

Five changed copies of segments say something false about what joins the segments. We made
them from the segments of a trial of the load of `ABC/check.ml` (HOL Light's core and the first
33 files of the load, in 6 segments of 150 MB), and again from the pruned segments of the
finished runs:

- **a**, an axiom: a segment with one more axiom line at its end. Its statement is `S = v`,
  where `S` is the statement of an axiom line that the replay had answered by a theorem of an
  earlier segment, and `v` is a variable.
- **b**, a missing name: a segment without one of its name lines `HTL_n` that the next segment
  uses.
- **c**, another definition: a segment with one more definition at its end, of a constant that
  the first segment defines and this one does not use, as a term of another type.
- **c2**, another definition of the same type: a segment in which its definition of the
  constant `F` is changed to `F = T`.
- **d**, a name for two theorems: a segment with one more name line at its end, which gives
  the last name of the segment to another theorem of it. (The first four controls are those of
  the Fermat repository; this one is added here, where the headline theorems are found by
  their names.)

`holtrace-verify` accepts all five files: each is a correct trace by itself (HOLTrace's
documentation says that this checker does not look whether a name refers to several theorems).
The replay refuses each of them: for **a** and **b** no theorem of an earlier segment states
the axiom line (`LINK-FAILED`), and the replay makes no axiom; for **c** and **c2** the kernel
does not accept the definition beside the session's (`mk_const`, `EQ_MP`); for **d** the
restore function takes no name twice. The link check refuses each of them (`LINK-REFUSED`) and
prints the segment, the line and the statement.
`holtrace/controls.sh WORK_DIR RUN_NAME` makes these five controls from the segments of any
finished run (`RUN_NAME/pruned`: from its pruned segments) and prints the three verdicts for
each. On our trial and on the pruned segments of our runs all five were refused by both, every
time. The script takes several minutes (3 to 7 for the last seven runs, on a machine that
ran other loads): five replay sessions restore the segments up to their
control, which the script puts into a segment in the middle of the run.

## What is not proved

- `Beal/check.ml` is not re-checked at all (its three headline theorems, Beal's conjecture
  among them): see "What is re-checked and what is not" at the top.
- The checks show that statements have derivations from the three axioms of HOL Light by the
  ten rules of inference and the two rules of definition of its kernel. WHICH statements, is
  fixed for the twenty statements over the core (Fermat's Last Theorem and Catalan's
  conjecture among them) by the replay alone: it parses them in the plain core. For the other
  headline theorems it is fixed relative to the traced session: the restored theorem and the
  theorem of the traced session have the same digest of the statement and of all definitions
  under it. That the traced session printed and digested its own theorems as an ordinary load
  does is taken on trust, or checked with `untraced_statements.sh`; that the text in the main
  README is what that session printed can be seen in `printed.txt` of a run.
- Nothing checks what a constant MEANS. Whether `riemann_zeta` is the Riemann zeta function,
  `number_field` a number field or `diophantine` Diophantine is for the reader of the
  definitions: they are in HOL Light's library and in this repository (the main README says
  where), and `top.txt` of a run writes out all of them that stand under a headline statement,
  as the last segment gives them (the digests say that these are the definitions of the traced
  session). The same holds for the constants of the core under the statement of Fermat's Last
  Theorem (`<=`, `EXP`, `+`, the numerals) and under the two statements of Catalan's
  conjecture (in the form over the integers also `int_pow`, `int_sub`, `int_neg`,
  `int_of_num` and the real numbers of the core, on which its integers are built), and under
  the twelve consequences of the abc conjecture that are over the core (`FINITE`, `INFINITE`,
  `prime`, `num_divides`, `num_coprime`, `FACT`, the congruences, and in two of them the real
  numbers), and under `PRIMES_BETWEEN_CUBES` and `CONSECUTIVE_FOURFULL` (`prime`,
  `num_divides`, `EXP`, `<`, `<=`, `+`, the numerals), and under
  `ARTIN_PRIMITIVE_ROOT_INFINITE` (`INFINITE`, `prime`, `num_divides`, `int_pow`, `int_neg`,
  `int_of_num`, the congruence of integers, and the real numbers of the core).
- The replay rests on the kernel of HOL Light, on OCaml and on HOLTrace's restore function.
  The second route rests on `holtrace-verify`, which HOLTrace's documentation calls
  experimental and less reviewed than the kernel, on `seglink.py` and on SHA-256. The
  comparison of the headline lines rests on `statement_digest.ml` (in two sessions with two
  kernels), on `seglink.py` and on SHA-256. No part of any of them is itself verified.
- Nothing is proved about the tracer with cuts or about the inferences of the traced session,
  and nothing needs to be: a wrong segment is refused, or it is the trace of another correct
  derivation, and then the headline lines show whether it is a derivation of the same
  statements.
- The controls show that five falsifications of the links are refused, not that every one is.
- Not tried: OCaml 5.2 and 5.3 (before 5.2 the script stops: the tracer with cuts needs the
  `Dynarray` of 5.2), other commits of HOL Light, other releases of HOLTrace, systems other
  than Linux.
- A trial (`HT_FILES`) checks the scripts, not the proofs.
