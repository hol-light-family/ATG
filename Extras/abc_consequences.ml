(* ========================================================================= *)
(* The classical consequences of the abc conjecture,                         *)
(* proved unconditionally.                                                   *)
(*                                                                           *)
(* Each theorem below is proved in the file named, from the abc theorem:     *)
(* ABC_RATIONAL_REDUCTION of ABC/abc_rational_deduction.ml, which states the *)
(* proposition abc_conjecture of ABC/abc_basic.ml. The proofs cite it, or    *)
(* its forms ABC_APP_COPRIME (ABC/abc_app_lib.ml), ABC_APP_GCD               *)
(* (Extras/abc_app_restored.ml) and ABC_APP_HALL_ABC                         *)
(* (Extras/abc_app_hall.ml); no statement has abc_conjecture as a            *)
(* hypothesis.                                                               *)
(* All finiteness statements are ineffective (no explicit lists).            *)
(*                                                                           *)
(* - ABC_APP_NON_WIEFERICH (Extras/abc_app_silverman.ml): for every a >= 2   *)
(*   there are infinitely many primes p with a^(p-1) not congruent to 1      *)
(*   modulo p^2. J. H. Silverman, J. Number Theory 30 (1988) 226-237.        *)
(* - ABC_APP_DABROWSKI (Extras/abc_app_brocard.ml): for every a > 0 the      *)
(*   equation n! + a = m^2 has finitely many solutions (n,m).                *)
(*   A. Dabrowski, Nieuw Arch. Wisk. 14 (1996) 321-324.                      *)
(* - ABC_APP_BROCARD (Extras/abc_app_brocard.ml): n! + 1 = m^2 has finitely  *)
(*   many solutions. M. Overholt, Bull. London Math. Soc. 25 (1993) 104.     *)
(* - ABC_APP_POWERFUL_TRIPLES (Extras/abc_app_erdos.ml): only finitely many  *)
(*   n > 0 have n, n + 1, n + 2 all powerful (Erdos). A. Granville and       *)
(*   T. J. Tucker, Notices AMS 49 (2002) 1224-1231.                          *)
(* - ABC_APP_ERDOS_WOODS (Extras/abc_app_erdos.ml): only finitely many pairs *)
(*   0 < x < y such that x + i and y + i have the same prime divisors for    *)
(*   i = 0, 1, 2. M. Langevin, C. R. Acad. Sci. Paris 317 (1993) 441-444.    *)
(* - ABC_APP_PILLAI (Extras/abc_app_pillai.ml): for every k > 0 the equation *)
(*   x^m = y^n + k has finitely many solutions with x, y, m, n >= 2, all     *)
(*   exponents at once. Granville and Tucker (2002).                         *)
(* - ABC_APP_HALL_WEAK (Extras/abc_app_hall.ml): for every e > 0 there is C  *)
(*   with x <= C abs(x^3 - y^2)^(2 + e) whenever x^3 differs from y^2        *)
(*   (weak Hall conjecture). M. Hall, Jr., Computers in Number Theory        *)
(*   (1971) 173-198; Granville and Tucker (2002).                            *)
(* - ABC_APP_FERMAT_CATALAN (Extras/abc_app_fermat_catalan.ml): x^p + y^q =  *)
(*   z^r has finitely many solutions (x,y,z,p,q,r) with x, y >= 2 coprime,   *)
(*   p, q, r > 0 and 1/p + 1/q + 1/r < 1. H. Darmon and A. Granville,        *)
(*   Bull. London Math. Soc. 27 (1995) 513-543; Granville and Tucker.        *)
(* - ABC_APP_FERMAT_TYPE_CURVES (Extras/abc_app_curves.ml): finitely many    *)
(*   (x,y,p,q) with x, y nonzero rationals, p, q >= 2,                       *)
(*   1/p + 1/q + 1/max(p,q) < 1 and x^p + y^q = 1. Granville and Tucker.     *)
(* - ABC_APP_NAGELL_LJUNGGREN (Extras/abc_app_nagell_ljunggren.ml): the      *)
(*   equation (x^n - 1)/(x - 1) = y^q of Nagell and Ljunggren has finitely   *)
(*   many solutions (x,y,n,q) with x, y >= 2, n >= 3 and q >= 2.             *)
(* - ABC_APP_CONSECUTIVE_FULL (Extras/abc_app_full_numbers.ml): if           *)
(*   1/k + 1/l < 1, only finitely many n > 0 have n k-full and n + 1 l-full  *)
(*   (m is k-full if p^k divides m for every prime divisor p of m).          *)
(* - ABC_APP_CONSECUTIVE_THREEFULL (Extras/abc_app_full_numbers.ml): only    *)
(*   finitely many n > 0 have n and n + 1 both 3-full (a question of         *)
(*   Erdos).                                                                 *)
(* - ABC_APP_COCHRANE_DRESSLER (Extras/abc_app_same_primes.ml): for every    *)
(*   e > 0 there is C > 0 with b - a >= C a^(1/2 - e) for all 0 < a < b      *)
(*   that have the same prime divisors. T. Cochrane and R. E. Dressler,      *)
(*   Mathematics of Computation 68 (1999), 395-401.                          *)
(* - ABC_APP_NON_WIEFERICH_COUNT (Extras/abc_app_silverman.ml): for every    *)
(*   a >= 2 there is c > 0 such that, for all large x, at least c log x      *)
(*   primes p <= x have a^(p-1) not congruent to 1 modulo p^2.               *)
(*   Silverman (1988).                                                       *)
(* - ABC_APP_POWERFUL_POWER_MINUS_ONE (Extras/abc_app_powerful_terms.ml):    *)
(*   only finitely many of the numbers x^n - 1 with x >= 2 and n >= 3 are    *)
(*   powerful, all x and n at once.                                          *)
(* - ABC_APP_POWERFUL_MERSENNE (Extras/abc_app_powerful_terms.ml): for       *)
(*   every a >= 2 only finitely many of the numbers a^n - 1 are powerful.    *)
(* - ABC_APP_POWERFUL_FIBONACCI (Extras/abc_app_powerful_terms.ml): only     *)
(*   finitely many Fibonacci numbers are powerful. P. Ribenboim and          *)
(*   P. G. Walsh, Journal of Number Theory 74 (1999), 134-147.               *)
(* ABC_APP_WIEFERICH_LIFT and ABC_APP_SILVERMAN_DENSITY                      *)
(* (Extras/abc_app_silverman.ml), ABC_APP_INV_SUM_41_42                      *)
(* (Extras/abc_app_fermat_catalan.ml), ABC_APP_RADICAL_FULL                  *)
(* (Extras/abc_app_full_numbers.ml) and FIB_LUCAS_IDENTITY                   *)
(* (Extras/abc_app_powerful_terms.ml) hold without the abc theorem.          *)
(* This file binds no name: it loads the proof of the abc conjecture         *)
(* (ABC/abc_conjecture.ml) and the eleven files named above.                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_conjecture.ml";;
needs "Extras/abc_app_silverman.ml";;
needs "Extras/abc_app_brocard.ml";;
needs "Extras/abc_app_erdos.ml";;
needs "Extras/abc_app_pillai.ml";;
needs "Extras/abc_app_hall.ml";;
needs "Extras/abc_app_fermat_catalan.ml";;
needs "Extras/abc_app_curves.ml";;
needs "Extras/abc_app_nagell_ljunggren.ml";;
needs "Extras/abc_app_full_numbers.ml";;
needs "Extras/abc_app_same_primes.ml";;
needs "Extras/abc_app_powerful_terms.ml";;
type_invention_error := true;;

prioritize_real();;
prioritize_num();;
