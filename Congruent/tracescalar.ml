(* ========================================================================= *)
(* The scalar series of a vector valued form with the shape of a generating  *)
(* series of twisted traces: its coefficients, its expansion at +i oo, and   *)
(* its growth at the cusps of Gamma_0(16).                                   *)
(*                                                                           *)
(* Let f = (f_h), h modulo 64, be a weakly holomorphic form of weight 3/2    *)
(* for the Weil representation of the discriminant form (Z/64, x^2/128)      *)
(* whose components have the expansions                                      *)
(*                                                                           *)
(*   f_h(z) = p_h e(-d0 z/128) + sum_{d >= 1} t(d,h) e(d z/128),             *)
(*                                                                           *)
(* e(x) = exp(2 pi i x), where d0 = 7 (mod 8), r^2 = -d0 (mod 128), and p_h  *)
(* is i sqrt(d0), -i sqrt(d0), 0 for h = r, for h = -r (mod 64) and for the  *)
(* other h: this is tunnell_trace_form d0 r f t of                           *)
(* Congruent/traceprojection.ml, the shape of the generating series of the   *)
(* twisted traces of a harmonic function over the Heegner forms of level 32  *)
(* and discriminant -d0 d. Its scalar projection is                          *)
(*                                                                           *)
(*   F(z) = (1/2) sum_{h = 0}^{63} chi4(h) f_h(16 z)                         *)
(*                                                                           *)
(* (tunnell_projection f), with the odd character chi4 modulo 4. Below       *)
(* q = e(z) = nome (&1) z, q^(1/8) = nome (&8) z, q^(1/4) = nome (&4) z,     *)
(* eta = modular_eta, and H1 = tunnell_h1 = q^(1/8) (1 + q - ...) is the     *)
(* form of weight 3/2 of Congruent/tunnellh1.ml.                             *)
(*                                                                           *)
(*   TUNNELL_TRACE_FORM_COEFFICIENTS: for d >= 1, t(d,h) = 0 unless          *)
(*     d = h^2 (mod 128), t(d,-h) = -t(d,h) and t(d,h + 64) = t(d,h).        *)
(*   TUNNELL_PROJECTION_SUMS: on the upper half-plane                        *)
(*       F = kappa q^(1/8 - m) + q^(1/8) sum_{n >= 0} s(n) q^n,              *)
(*     where m = (d0 + 1)/8, kappa = chi4(r) i sqrt(d0), and                 *)
(*     s(n) = chi4(h) t(8 n + 1,h) for every h with h^2 = 8 n + 1 (mod 128). *)
(*   TUNNELL_PROJECTION_QUOTIENT_CUSPS: the quotient F / H1 is bounded as    *)
(*     Im z -> +oo along -1/z, z/(4 z + 1), z/(8 z + 1) and z/(1 - 4 z),     *)
(*     that is, at the cusps 0, 1/4, 1/8 and 3/4 of Gamma_0(16), and         *)
(*     q^(1/4) (F / H1)(z/(2 z + 1)) is bounded: at the cusp 1/2 it has at   *)
(*     most a simple pole.                                                   *)
(*                                                                           *)
(* Method. The coefficients: with w = e(z/128), the function w^d0 f_h is the *)
(* sum of a power series in w with the coefficient t(d,h) at w^(d + d0)      *)
(* (TRSC_TRACE_FORM_POLE_SERIES), and a function has only one such expansion *)
(* (QSERIES_UNIQUE). The law f_h(z + 1) = e(h^2/128) f_h(z) multiplies the   *)
(* coefficient of w^n by e(n/128) on one side and by e((d0 + h^2)/128) on    *)
(* the other; f_(-h) = -f_h, since a form of weight 3/2 is odd in the index  *)
(* (DWEIL_AUTOMORPHIC_ODD); and f_(h + 64) = f_h.                            *)
(*                                                                           *)
(* The expansion of F: f_h(16 z) is a series in q^(1/8) = e(16 z/128). A     *)
(* function v on the integers that is even, has the period 64 and vanishes   *)
(* outside the classes of h and -h modulo 64, h odd, has v(h) as half of its *)
(* sum over a period (TRSC_VSUM_PAIR). This applies to chi4 p, with h = r,   *)
(* and to chi4 t(d,.) for d = h^2 (mod 128), because the odd square roots of *)
(* h^2 modulo 128 are h and -h modulo 64 (TRSC_SQUARE_ROOTS_64). The sum of  *)
(* the chi4(h) t(d,h) vanishes unless d = 1 (mod 8), the square of an odd    *)
(* number (TRSC_CLASS_SUM); so only the exponents (8 n + 1)/8 occur.         *)
(*                                                                           *)
(* The cusps: H1 u = eta^3 for the function u(z) = t(z/4) of                 *)
(* Modular/hauptmodul_16.ml (t = fermat_t), so F / H1 = u K with             *)
(* K = F / eta^3, and along the five maps                                    *)
(*                                                                           *)
(*   K = C sum_{k = 0}^{63} (S w_j)(k) f_k(w) / eta(z)^3                     *)
(*                                                                           *)
(* with a constant C and w = z/16, z + 1/4, 4 z + 1/2, z - 1/4, z/4 + 1/8    *)
(* (TUNNELL_PROJECTION_ETA_INVERSION, TUNNELL_PROJECTION_ETA_CUSP). The      *)
(* vectors S w_j are supported on even classes k (TUNNELL_VECTOR_SUPPORT).   *)
(* There f_k has no principal part, and its expansion begins at the least    *)
(* d >= 1 with d = k^2 (mod 128), which is at least 128 for k = 16 (mod 32), *)
(* 16 for k = 4 (mod 8), 4 for k = 2 (mod 4) and 64 for k = 8 (mod 16)       *)
(* (TRSC_SUPPORT_ORDERS, TRSC_EVEN_COMPONENT_BOUND). So the sum is           *)
(* O(q^(1/16)) for w = z/16 and O(q^(1/8)) for the other four w, while       *)
(* q^(1/8) / eta^3 tends to 1: K is bounded at the cusps 1/4, 1/8, 3/4 and   *)
(* 1/2, and q^(1/16) K(-1/z) is bounded. Finally u is bounded at 1/4, 1/8    *)
(* and 3/4, u(-1/z) = s(z/16) is O(q^(1/16)) (s = fermat_s), and             *)
(* q^(1/4) u(z/(2 z + 1)) is bounded (FERMAT_T_QUARTER_INVERSION,            *)
(* FERMAT_T_QUARTER_CUSPS).                                                  *)
(*                                                                           *)
(* Sources: M. Eichler and D. Zagier, The Theory of Jacobi Forms (Progress   *)
(* in Mathematics 55, 1985), section 5, for the passage between vector       *)
(* valued forms for the module Z/2N and scalar forms of half-integral        *)
(* weight; C. Alfes and S. Ehlen, "Twisted traces of CM values of weak Maass *)
(* forms", for generating series of twisted traces as vector valued forms of *)
(* weight 3/2 with a principal part of this shape; J. B. Tunnell, A          *)
(* classical Diophantine problem and modular forms of weight 3/2             *)
(* (Inventiones mathematicae 72, 1983), for the form of weight 3/2 on        *)
(* Gamma_0(16) whose part with the exponents 1 (mod 8) is H1; N. Koblitz,    *)
(* Introduction to Elliptic Curves and Modular Forms, chapter IV, for forms  *)
(* of half-integral weight and their expansions at the cusps.                *)
(* ========================================================================= *)

needs "Congruent/tunnellh1.ml";;
needs "Congruent/traceprojection.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Parities and squares. An integer whose square is odd is odd; so are a     *)
(* square root r of -d0 modulo 128 for d0 = 7 (mod 8) and a square root of   *)
(* 8 n + 1 modulo 128. For odd h the classes of h and of -h modulo 64 are    *)
(* different, and no even number lies in them.                               *)
(* ------------------------------------------------------------------------- *)

let TRSC_NOT_CONG_0_1 = prove
 (`~((&0:int == &1) (mod &2))`,
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);;

let TRSC_SQUARE_ODD = prove
 (`!x:int. (x pow 2 == &1) (mod &2) ==> (x == &1) (mod &2)`,
  MESON_TAC[TNL_CONG_2_CASES; INT_DIVIDES_ONE;
    INT_ARITH `~(&2:int = &1) /\ ~(&2:int = -- &1)`; INTEGER_RULE
     `!x n:int. (x == &0) (mod n) /\ (x pow 2 == &1) (mod n)
                ==> n divides &1`]);;

let TRSC_ROOT_ODD = prove
 (`!d0 r:int. (d0 == 7) (mod 8) /\ (r pow 2 == -- &d0) (mod &128)
              ==> (r == &1) (mod &2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_congruent] THEN STRIP_TAC THEN
  MATCH_MP_TAC TRSC_SQUARE_ODD THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[int_congruent; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `x:int` THEN DISCH_TAC THEN
  X_GEN_TAC `y:int` THEN DISCH_TAC THEN
  EXISTS_TAC `&64 * y - &4 * x - &4:int` THEN
  REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC);;

let TRSC_SQUARE_CLASS_ODD = prove
 (`!n h:int. (h pow 2 == &(8 * n + 1)) (mod &128) ==> (h == &1) (mod &2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TRSC_SQUARE_ODD THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL; int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `y:int`) THEN
  EXISTS_TAC `&64 * y + &4 * &n:int` THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let TRSC_ODD_NOT_NEG = prove
 (`!x h:int. (h == &1) (mod &2)
             ==> ~((x == h) (mod &64) /\ (x == --h) (mod &64))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC TRSC_NOT_CONG_0_1 THEN REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[int_congruent; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `c:int` THEN DISCH_TAC THEN
  X_GEN_TAC `a:int` THEN DISCH_TAC THEN
  X_GEN_TAC `b:int` THEN DISCH_TAC THEN
  EXISTS_TAC `&16 * (a - b) + c:int` THEN
  REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC);;

let TRSC_EVEN_NOT_ODD_CLASS = prove
 (`!k r:int. (k == &0) (mod &2) /\ (r == &1) (mod &2)
             ==> ~((k == r) (mod &64)) /\ ~((k == --r) (mod &64))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
  MP_TAC TRSC_NOT_CONG_0_1 THEN REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[int_congruent; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a:int` THEN DISCH_TAC THEN
  X_GEN_TAC `b:int` THEN DISCH_TAC THEN
  X_GEN_TAC `c:int` THEN DISCH_TAC THENL
   [EXISTS_TAC `&32 * c - a + b:int`;
    EXISTS_TAC `a + b - &32 * c:int`] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The square roots modulo 128 of the square of an odd number h: they are    *)
(* h and -h modulo 64. Write x = 2 a + 1 and h = 2 b + 1; then               *)
(* x^2 - h^2 = 4 (a - b) (a + b + 1), where exactly one factor is odd, and   *)
(* an odd number 2 c + 1 has the inverse 1 - 2 c + 4 c^2 - 8 c^3 + 16 c^4    *)
(* modulo 32.                                                                *)
(* ------------------------------------------------------------------------- *)

let TRSC_SQUARE_ROOTS_64 = prove
 (`!x h:int.
        (x == &1) (mod &2) /\ (h == &1) (mod &2) /\
        (x pow 2 == h pow 2) (mod &128)
        ==> (x == h) (mod &64) \/ (x == --h) (mod &64)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:int`) (X_CHOOSE_TAC `e:int`))) THEN
  X_CHOOSE_THEN `c:int` DISJ_CASES_TAC (SPEC `a - b:int` TPROJ_PARITY) THENL
   [DISJ1_TAC THEN
    EXISTS_TAC
     `e * (&1 - &2 * (b + c) + &4 * (b + c) pow 2 - &8 * (b + c) pow 3 +
           &16 * (b + c) pow 4) - (b + c) pow 5 * (a - b):int`;
    DISJ2_TAC THEN
    EXISTS_TAC
     `e * (&1 - &2 * c + &4 * c pow 2 - &8 * c pow 3 + &16 * c pow 4) -
      c pow 5 * (a + b + &1):int`] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* If d + 1 is the square of an odd number modulo 128 then 8 divides d; and  *)
(* d0 + 1 = 8 ((d0 + 1) DIV 8) for d0 = 7 (mod 8).                           *)
(* ------------------------------------------------------------------------- *)

let TRSC_ODD_CLASS_EXPONENT = prove
 (`!d x:int. (x == &1) (mod &2) /\ (&(d + 1) == x pow 2) (mod &128)
             ==> 8 divides d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP TPROJ_ODD_SQUARE) MP_TAC) THEN
  REWRITE_TAC[num_divides; int_divides; int_congruent; GSYM INT_OF_NUM_ADD;
              LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a:int` THEN DISCH_TAC THEN
  X_GEN_TAC `b:int` THEN DISCH_TAC THEN
  EXISTS_TAC `&16 * a + b:int` THEN
  REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC);;

let TRSC_LEVEL_DIV = prove
 (`!d0. (d0 == 7) (mod 8) ==> 8 * ((d0 + 1) DIV 8) = d0 + 1`,
  GEN_TAC THEN REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN MP_TAC(SPECL [`d0:num`; `8`] DIVISION) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(d0 + 1) DIV 8 = d0 DIV 8 + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The character chi4 is odd.                                                *)
(* ------------------------------------------------------------------------- *)

let TRSC_CHI4_NEG = prove
 (`!h. dirichlet_chi4(--h) = --dirichlet_chi4 h`,
  GEN_TAC THEN
  X_CHOOSE_THEN `m:int` (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
   (SPEC `h:int` TPROJ_MOD_4) THEN
  REWRITE_TAC[INT_ARITH `--(&4 * m):int = &4 * --m /\ --(&4 * m + &1):int = &4
    * (--m - &1) + &3 /\ --(&4 * m + &2):int = &4 * (--m - &1) + &2 /\ --(&4 *
    m + &3):int = &4 * (--m - &1) + &1`; DIRICHLET_CHI4_VALUES;
    COMPLEX_NEG_NEG; COMPLEX_NEG_0]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the residues modulo n of a function g with the period n: the    *)
(* sum over j = 0, ..., n - 1 of the g(j) with j = a (mod n) is g(a). Hence, *)
(* for an even function v with the period 64 that vanishes outside the       *)
(* classes of h and -h modulo 64, h odd, half the sum of the v(j) over       *)
(* j = 0, ..., 63 is v(h).                                                   *)
(* ------------------------------------------------------------------------- *)

let TRSC_VSUM_RESIDUE_CLASS = prove
 (`!n (g:int->real^M) a.
        ~(n = 0) /\ (!x. g(x + &n) = g x)
        ==> vsum (0..n - 1)
                 (\j. if (&j == a) (mod &n) then g(&j) else vec 0) =
            g a`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `i0 = num_of_int(a rem &n)` THEN
  SUBGOAL_THEN `&i0:int = a rem &n /\ i0 < n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `vsum (0..n - 1) (\j. if j = i0 then (g:int->real^M) a
    else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ASM_CASES_TAC `j:num = i0` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SMT_TAC[INT_REM_MOD_SELF; DWEIL_PERIODIC_CONG];
      SUBGOAL_THEN `~((&j:int == a) (mod &n))`
       (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `~(j:num = i0)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      SUBGOAL_THEN `a rem &n = &j rem &n` SUBST1_TAC THENL
       [ASM_SMT_TAC[INT_REM_EQ];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
        REWRITE_TAC[INT_POS; INT_OF_NUM_LT] THEN ASM_ARITH_TAC]];
    REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0] THEN
    SUBGOAL_THEN `i0 <= n - 1` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC]);;

let TRSC_VSUM_PAIR = prove
 (`!(v:int->complex) h.
        (h == &1) (mod &2) /\
        (!x. v(x + &64) = v x) /\
        (!x. v(--x) = v x) /\
        (!x. ~(v x = Cx(&0))
             ==> (x == h) (mod &64) \/ (x == --h) (mod &64))
        ==> vsum (0..63) (\j. v(&j)) / Cx(&2) = v h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `vsum (0..63) (\j. (v:int->complex)(&j)) =
    vsum (0..63)
         (\j. (if (&j:int == h) (mod &64) then v(&j) else Cx(&0)) +
              (if (&j:int == --h) (mod &64) then v(&j) else Cx(&0)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ_NUMSEG; TRSC_ODD_NOT_NEG; COMPLEX_ADD_LID;
     COMPLEX_ADD_RID];
    ALL_TAC] THEN
  SIMP_TAC[VSUM_ADD; FINITE_NUMSEG] THEN
  MP_TAC(ISPECL [`64`; `v:int->complex`] TRSC_VSUM_RESIDUE_CLASS) THEN
  ASM_REWRITE_TAC[ARITH_EQ; COMPLEX_VEC_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The additive characters a |-> e(a / n) = exp(2 pi i a / n) separate the   *)
(* classes modulo n. The powers of the nome exp(2 pi i z / 128): the value   *)
(* at z = 1, the exponentials of the expansions, and the substitution        *)
(* z |-> 16 z; the nome exp(2 pi i z) at z / 16.                             *)
(* ------------------------------------------------------------------------- *)

let TRSC_CEXP_EQ = prove
 (`!n a b:int.
        ~(n = 0)
        ==> (cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a / &n)) =
             cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int b / &n)) <=>
             (a == b) (mod &n))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN REWRITE_TAC[DWEIL_CEXP_CONG] THEN
  DISCH_TAC THEN REWRITE_TAC[INT_CONG] THEN
  ASM_SMT_TAC[DWEIL_CEXP_EQ_1; INT_SUB; DWEIL_CEXP_ADD; DWEIL_CEXP_NEG;
    CEXP_NEG; COMPLEX_MUL_RINV; CEXP_NZ]);;

let TRSC_NOME_1_POW = prove
 (`!n d. nome (&n) (Cx(&1)) pow d =
         cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&d) / &n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOME_POW; nome; int_of_num_th; CX_DIV] THEN
  AP_TERM_TAC THEN REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let TRSC_CEXP_NOME = prove
 (`!n d z. cexp(Cx(&2) * Cx pi * ii * Cx(&d / &n) * z) =
           nome (&n) z pow d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOME_POW; nome] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING);;

let TRSC_NOME_DILATION_16 = prove
 (`!z. nome (&128) (Cx(&16) * z) = nome (&8) z`,
  GEN_TAC THEN REWRITE_TAC[nome] THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let TRSC_NOME_DIV_16 = prove
 (`!z. nome (&1) (z / Cx(&16)) = nome (&16) z`,
  REWRITE_TAC[nome; COMPLEX_DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* A power series without constant term, summed from the index 0.            *)
(* ------------------------------------------------------------------------- *)

let TRSC_SERIES_FROM_1 = prove
 (`!a q l.
        ((\n. a n * q pow n) sums l) (from 1)
        ==> ((\n. (if n = 0 then Cx(&0) else a n) * q pow n) sums l)
            (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\n. (if n = 0 then Cx(&0) else a n) * q pow n) =
    (\n. if n IN from 1 then a n * q pow n else vec 0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_FROM; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[FROM_0; SERIES_RESTRICT]]);;

(* ------------------------------------------------------------------------- *)
(* The expansions of the components of a form f with the shape of the trace  *)
(* form, in powers of q = exp(2 pi i z / 128): f_h - p(h) / q^d0 is the sum  *)
(* of the t(d,h) q^d over d >= 1. The principal coefficients p(h) vanish for *)
(* even h (the root r is odd), and half the sum of the chi4(j) p(j) over     *)
(* j = 0, ..., 63 is chi4(r) i sqrt(d0): the function chi4 p is even, and    *)
(* it is supported on the classes of r and -r modulo 64.                     *)
(* ------------------------------------------------------------------------- *)

let TRSC_TRACE_FORM_AUTOMORPHIC = prove
 (`!d0 r f t. tunnell_trace_form d0 r f t ==> dweil_automorphic 32 (&3) f`,
  SIMP_TAC[tunnell_trace_form; dweil_weak_form]);;

let TRSC_TRACE_FORM_SUMS = prove
 (`!d0 r f t.
        tunnell_trace_form d0 r f t
        ==> ?p. (!k. (k == &0) (mod &2) ==> p k = Cx(&0)) /\
                vsum (0..63) (\j. dirichlet_chi4 (&j) * p (&j)) / Cx(&2) =
                dirichlet_chi4 r * ii * Cx(sqrt(&d0)) /\
                !h z. &0 < Im z
                      ==> ((\d. t d h * nome (&128) z pow d) sums
                           (f h z - p h / nome (&128) z pow d0)) (from 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tunnell_trace_form] THEN STRIP_TAC THEN
  EXISTS_TAC
   `\h:int. if (h == r) (mod &64) then ii * Cx(sqrt(&d0))
            else if (h == --r) (mod &64) then --(ii * Cx(sqrt(&d0)))
            else Cx(&0)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(r:int == &1) (mod &2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TRSC_ROOT_ODD];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TRSC_EVEN_NOT_ODD_CLASS];
    MP_TAC(ISPECL
     [`\x:int. dirichlet_chi4 x *
               (if (x == r) (mod &64) then ii * Cx(sqrt(&d0))
                else if (x == --r) (mod &64) then --(ii * Cx(sqrt(&d0)))
                else Cx(&0))`;
      `r:int`] TRSC_VSUM_PAIR) THEN
    REWRITE_TAC[INT_CONG_REFL] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[TRSC_CHI4_NEG; COMPLEX_ENTIRE;
      DE_MORGAN_THM; INTEGER_RULE `!x r n:int. ((x + n == r) (mod n) <=> (x ==
      r) (mod n)) /\ ((--x == r) (mod n) <=> (x == --r) (mod n)) /\ ((--x ==
      --r) (mod n) <=> (x == r) (mod n))`] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `x:int` THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC DIRICHLET_CHI4_CONG THEN CONV_TAC INTEGER_RULE;
      MP_TAC(SPECL [`x:int`; `r:int`] TRSC_ODD_NOT_NEG) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(x:int == r) (mod &64)` THEN
      ASM_CASES_TAC `(x:int == --r) (mod &64)` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:int`; `z:complex`]) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; TRSC_CEXP_NOME; CEXP_NEG;
                    complex_div]]);;

(* ------------------------------------------------------------------------- *)
(* So q^d0 f_h is the sum of a power series in q, with the coefficient       *)
(* t(d,h) at q^(d + d0) for d >= 1.                                          *)
(* ------------------------------------------------------------------------- *)

let TRSC_TRACE_FORM_POLE_SERIES = prove
 (`!d0 r f t.
        tunnell_trace_form d0 r f t
        ==> ?a. (!h d. 1 <= d ==> a h (d + d0) = t d h) /\
                !h z. &0 < Im z
                      ==> ((\n. a h n * nome (&128) z pow n) sums
                           nome (&128) z pow d0 * f h z) (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int->complex`
   (ASSUME_TAC o CONJUNCT2 o CONJUNCT2) o MATCH_MP TRSC_TRACE_FORM_SUMS) THEN
  EXISTS_TAC
   `\(h:int) n. (if n < d0 then Cx(&0)
                 else if n - d0 = 0 then Cx(&0) else t (n - d0) h) +
                (if n = 0 then p h else Cx(&0))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[COMPLEX_ADD_RID];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:int`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TRSC_SERIES_FROM_1) THEN
  MP_TAC(ISPECL
   [`nome (&128) z`; `d0:num`;
    `\d. if d = 0 then Cx(&0) else (t:num->int->complex) d h`;
    `(f:int->complex->complex) h z - p h / nome (&128) z pow d0`]
   TH1_QSERIES_SHIFT) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT
   `(q ==> r) ==> (p ==> q) ==> p ==> r`) THEN
  MP_TAC(SPECL [`&128`; `(p:int->complex) h`; `z:complex`] QSERIES_CONST) THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP SERIES_ADD) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
  BINOP_TAC THENL
   [ASM_SMT_TAC[COMPLEX_ADD_RDISTRIB; COMPLEX_ADD_SYM];
    SUBGOAL_THEN `~(nome (&128) z pow d0 = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients: t(d,h) = 0 unless d = h^2 (mod 128), by the law under   *)
(* z |-> z + 1; t(d,-h) = -t(d,h), because a form of weight 3/2 is odd in    *)
(* the index; and t(d,h + 64) = t(d,h). In each case two expansions of one   *)
(* function in powers of q are compared.                                     *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_TRACE_FORM_COEFFICIENTS = prove
 (`!d0 r f t.
        tunnell_trace_form d0 r f t
        ==> (!d h. 1 <= d /\ ~((&d:int == h pow 2) (mod &128))
                   ==> t d h = Cx(&0)) /\
            (!d h. 1 <= d ==> t d (--h) = --(t d h)) /\
            (!d h. 1 <= d ==> t d (h + &64) = t d h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRSC_TRACE_FORM_AUTOMORPHIC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:int->num->complex` STRIP_ASSUME_TAC o
    MATCH_MP TRSC_TRACE_FORM_POLE_SERIES) THEN
  SUBGOAL_THEN
   `(!h n. ~((a:int->num->complex) h n = Cx(&0))
           ==> (&n:int == &d0 + h pow 2) (mod &128)) /\
    (!h n. (a:int->num->complex) (--h) n = --Cx(&1) * a h n) /\
    (!h n. (a:int->num->complex) (h + &64) n = a h n)`
   (CONJUNCTS_THEN2 (LABEL_TAC "supp")
     (CONJUNCTS_THEN2 (LABEL_TAC "odd") (LABEL_TAC "per")))
  THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `h:int` THENL
     [MP_TAC(ISPECL
       [`&128`;
        `\z. nome (&128) (z + Cx(&1)) pow d0 *
             (f:int->complex->complex) h (z + Cx(&1))`;
        `\n. (a:int->num->complex) h n * nome (&128) (Cx(&1)) pow n`;
        `\n. (nome (&128) (Cx(&1)) pow d0 *
              cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(h pow 2) / &128))) *
             (a:int->num->complex) h n`;
        `&0`; `&0`] QSERIES_UNIQUE) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
         [MATCH_MP_TAC QSERIES_TRANSLATION THEN
          ASM_REWRITE_TAC[];
          X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
          MP_TAC(SPECL
           [`f:int->complex->complex`; `h:int`; `&1:int`; `z:complex`]
           TPROJ_TRANSLATION) THEN
          ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; int_of_num_th; INT_MUL_LID] THEN
          DISCH_THEN SUBST1_TAC THEN
          REWRITE_TAC[NOME_ADD; COMPLEX_POW_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
          GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
           [COMPLEX_RING `q * w * e * x = w * e * q * x`] THEN
          REPEAT(MATCH_MP_TAC SERIES_COMPLEX_LMUL) THEN ASM_SIMP_TAC[]];
        DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
        ASM_SIMP_TAC[TRSC_NOME_1_POW; GSYM DWEIL_CEXP_ADD;
          COMPLEX_FIELD `~(a = Cx(&0)) ==> (a * x = y * a <=> x = y)`;
          TRSC_CEXP_EQ; ARITH_EQ]];
      MP_TAC(ISPECL
       [`&128`;
        `\z. nome (&128) z pow d0 * (f:int->complex->complex) (--h) z`;
        `(a:int->num->complex) (--h)`;
        `\n. --Cx(&1) * (a:int->num->complex) h n`;
        `&0`; `&0`] QSERIES_UNIQUE) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`32`; `f:int->complex->complex`; `h:int`; `z:complex`]
        DWEIL_AUTOMORPHIC_ODD) THEN
      ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; ARITH_EQ] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; COMPLEX_RING
       `q * --x = --Cx(&1) * q * x`] THEN
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`&128`;
        `\z. nome (&128) z pow d0 * (f:int->complex->complex) h z`;
        `(a:int->num->complex) (h + &64)`; `(a:int->num->complex) h`;
        `&0`; `&0`] QSERIES_UNIQUE) THEN
      ASM_SMT_TAC[dweil_automorphic]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "supp" (MP_TAC o SPECL [`h:int`; `d + d0:num`]) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_ADD] THEN
    MATCH_ACCEPT_TAC(INTEGER_RULE
     `!a b c n:int. (a + b == b + c) (mod n) ==> (a == c) (mod n)`);
    DISCH_TAC THEN
    REMOVE_THEN "odd" (MP_TAC o SPECL [`h:int`; `d + d0:num`]) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sums of the chi4(j) t(d,j) over the classes j = 0, ..., 63. A term    *)
(* is not 0 only for odd j with j^2 = d (mod 128); so the sum vanishes       *)
(* unless d = 1 (mod 8), and for d = 8 n + 1 = h^2 (mod 128) only the        *)
(* classes of h and -h contribute, both the same: half the sum is            *)
(* chi4(h) t(d,h).                                                           *)
(* ------------------------------------------------------------------------- *)

let TRSC_CLASS_SUM = prove
 (`!d0 r f t.
        tunnell_trace_form d0 r f t
        ==> (!d. ~(8 divides d)
                 ==> vsum (0..63)
                          (\j. dirichlet_chi4 (&j) * t (d + 1) (&j)) =
                     Cx(&0)) /\
            (!n h. (h pow 2 == &(8 * n + 1)) (mod &128)
                   ==> vsum (0..63)
                            (\j. dirichlet_chi4 (&j) *
                                 t (8 * n + 1) (&j)) / Cx(&2) =
                       dirichlet_chi4 h * t (8 * n + 1) h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TUNNELL_TRACE_FORM_COEFFICIENTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "van")
   (CONJUNCTS_THEN2 (LABEL_TAC "odd") (LABEL_TAC "per"))) THEN
  SUBGOAL_THEN
   `!d x. 1 <= d /\
          ~(dirichlet_chi4 x * (t:num->int->complex) d x = Cx(&0))
          ==> (x == &1) (mod &2) /\ (&d:int == x pow 2) (mod &128)`
  (LABEL_TAC "supp") THENL
   [ASM_SMT_TAC[COMPLEX_ENTIRE; DIRICHLET_CHI4_NONZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[COMPLEX_VEC_0; VSUM_EQ_0; TRSC_ODD_CLASS_EXPONENT];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRSC_SQUARE_CLASS_ODD) THEN
  MP_TAC(ISPECL
   [`\x:int. dirichlet_chi4 x * (t:num->int->complex) (8 * n + 1) x`;
    `h:int`] TRSC_VSUM_PAIR) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[TRSC_CHI4_NEG; ARITH_RULE `1 <= 8 * n + 1`] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `x:int` THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC DIRICHLET_CHI4_CONG THEN
    CONV_TAC INTEGER_RULE;
    CONV_TAC COMPLEX_RING;
    DISCH_TAC THEN MATCH_MP_TAC TRSC_SQUARE_ROOTS_64 THEN
    REMOVE_THEN "supp" (MP_TAC o SPECL [`8 * n + 1`; `x:int`]) THEN
    ASM_SMT_TAC[INT_CONG_SYM; INT_CONG_TRANS]]);;

(* ------------------------------------------------------------------------- *)
(* The expansion of the projection F(z), half the sum of the                 *)
(* chi4(j) f_j(16 z): with Q = exp(2 pi i z / 8) the components f_j(16 z)    *)
(* are series in Q, the principal part of F is chi4(r) i sqrt(d0) / Q^d0,    *)
(* and only the exponents d = 8 n + 1 occur in the rest. Hence               *)
(*                                                                           *)
(*   F = kappa q^(1/8) / q^((d0 + 1) / 8) + q^(1/8) sum_{n >= 0} s(n) q^n,   *)
(*   kappa = chi4(r) i sqrt(d0),   s(n) = chi4(h) t(8 n + 1,h)               *)
(*                                                                           *)
(* for every h with h^2 = 8 n + 1 (mod 128), where q = Q^8.                  *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_PROJECTION_SUMS = prove
 (`!d0 r f t.
        tunnell_trace_form d0 r f t
        ==> ?s. (!n h. (h pow 2 == &(8 * n + 1)) (mod &128)
                       ==> s n = dirichlet_chi4 h * t (8 * n + 1) h) /\
                !z. z IN upper_halfplane
                    ==> ((\n. s n * nome (&1) z pow n) sums
                         (tunnell_projection f z -
                          dirichlet_chi4 r * ii * Cx(sqrt(&d0)) *
                          nome (&8) z / nome (&1) z pow ((d0 + 1) DIV 8)) /
                         nome (&8) z) (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRSC_CLASS_SUM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:int->complex` STRIP_ASSUME_TAC o
    MATCH_MP TRSC_TRACE_FORM_SUMS) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP TRSC_LEVEL_DIV o CONJUNCT1 o
    REWRITE_RULE[tunnell_trace_form]) THEN
  EXISTS_TAC
   `\n. vsum (0..63)
             (\j. dirichlet_chi4 (&j) *
                  (t:num->int->complex) (8 * n + 1) (&j)) / Cx(&2)` THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\n. vsum (0..63)
               (\j. dirichlet_chi4 (&j) *
                    (t:num->int->complex) (8 * n + 1) (&j)) *
          nome (&8) z pow (8 * n + 1)) sums
     (vsum (0..63)
           (\j. dirichlet_chi4 (&j) *
                (f:int->complex->complex) (&j) (Cx(&16) * z)) -
      vsum (0..63) (\j. dirichlet_chi4 (&j) * (p:int->complex) (&j)) /
      nome (&8) z pow d0)) (from 0)`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`\n. vsum (0..63)
                (\j. dirichlet_chi4 (&j) *
                     (t:num->int->complex) (8 * n + 1) (&j)) *
           nome (&8) z pow (8 * n + 1)`;
      `vsum (0..63)
            (\j. dirichlet_chi4 (&j) *
                 (f:int->complex->complex) (&j) (Cx(&16) * z)) -
       vsum (0..63) (\j. dirichlet_chi4 (&j) * (p:int->complex) (&j)) /
       nome (&8) z pow d0`;
      `8`] SERIES_DILATION) THEN
    REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`\j d. dirichlet_chi4 (&j) * (t:num->int->complex) d (&j) *
             nome (&8) z pow d`;
      `\j. dirichlet_chi4 (&j) *
           ((f:int->complex->complex) (&j) (Cx(&16) * z) -
            (p:int->complex) (&j) / nome (&8) z pow d0)`;
      `from 1`; `0..63`] SERIES_VSUM_FINITE) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`&j:int`; `Cx(&16) * z`]) THEN
      ASM_SIMP_TAC[TRSC_NOME_DILATION_16; IM_MUL_CX; REAL_LT_MUL;
                   REAL_OF_NUM_LT; ARITH];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
     [ARITH_RULE `1 = 0 + 1`] THEN
    REWRITE_TAC[GSYM SUMS_REINDEX] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `d:num` THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
      SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN COND_CASES_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o MATCH_MP (MESON[DIVIDES_DIV_MULT; MULT_SYM]
         `8 divides d ==> 8 * d DIV 8 = d`)) THEN
        REFL_TAC;
        ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
      SIMP_TAC[COMPLEX_SUB_LDISTRIB; complex_div; COMPLEX_MUL_ASSOC; VSUM_SUB;
        VSUM_COMPLEX_RMUL; FINITE_NUMSEG]];
    DISCH_THEN(MP_TAC o SPEC `inv(Cx(&2) * nome (&8) z)` o
      MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
      SIMP_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1; GSYM COMPLEX_POW_POW;
        NOME_POW_NUM; ARITH_EQ] THEN
      MP_TAC(SPECL [`&8`; `z:complex`] NOME_NZ) THEN CONV_TAC COMPLEX_FIELD;
      ASM_REWRITE_TAC[tunnell_projection; COMPLEX_POW_POW;
        GSYM(MATCH_MP NOME_POW_NUM (ARITH_RULE `~(8 = 0)`)); COMPLEX_POW_ADD;
        COMPLEX_POW_1] THEN
      UNDISCH_TAC
       `vsum (0..63) (\j. dirichlet_chi4 (&j) * (p:int->complex) (&j)) /
        Cx(&2) = dirichlet_chi4 r * ii * Cx(sqrt(&d0))` THEN
      SUBGOAL_THEN `~(nome (&8) z pow d0 = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
      MP_TAC(SPECL [`&8`; `z:complex`] NOME_NZ) THEN
      CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The least exponents in the even classes. A natural number d >= 1 that is  *)
(* congruent to c modulo n, where c <= n, is at least c. For k in the        *)
(* supports of the five transforms S w_j the exponents d >= 1 with           *)
(* d = k^2 (mod 128) are at least 128 (k = 16 (mod 32), k^2 = 0), 16         *)
(* (k = 4 (mod 8), k^2 = 16), 4 (k = 2 (mod 4), k^2 = 4 (mod 32)) and 64     *)
(* (k = 8 (mod 16), k^2 = 64); all these k are even.                         *)
(* ------------------------------------------------------------------------- *)

let TRSC_CONG_LOWER = prove
 (`!d c n. (&d:int == &c) (mod &n) /\ 1 <= d /\ c <= n ==> c <= d`,
  ASM_SMT_TAC[INT_CONG_IMP_EQ]);;

let TRSC_SUPPORT_ORDERS = prove
 (`(!k:int. (k == &16) (mod &32)
            ==> (k == &0) (mod &2) /\
                !d. 1 <= d /\ (&d == k pow 2) (mod &128) ==> 128 <= d) /\
   (!k:int. (k == &4) (mod &8)
            ==> (k == &0) (mod &2) /\
                !d. 1 <= d /\ (&d == k pow 2) (mod &128) ==> 16 <= d) /\
   (!k:int. (k == &2) (mod &4)
            ==> (k == &0) (mod &2) /\
                !d. 1 <= d /\ (&d == k pow 2) (mod &128) ==> 4 <= d) /\
   (!k:int. (k == &8) (mod &16)
            ==> (k == &0) (mod &2) /\
                !d. 1 <= d /\ (&d == k pow 2) (mod &128) ==> 64 <= d)`,
  let tac n w =
    X_GEN_TAC `d:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN
    MATCH_MP_TAC TRSC_CONG_LOWER THEN EXISTS_TAC n THEN
    ASM_REWRITE_TAC[int_congruent] THEN CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_THEN `1 <= d` (K ALL_TAC) THEN EXISTS_TAC w THEN
    REPEAT(POP_ASSUM MP_TAC) THEN
    SPEC_TAC(`&d:int`,`x:int`) THEN GEN_TAC in
  REPEAT CONJ_TAC THEN X_GEN_TAC `k:int` THEN DISCH_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1 TPROJ_SUPPORT_SQUARES));
    FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1(CONJUNCT2
      TPROJ_SUPPORT_SQUARES)));
    FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT2(CONJUNCT2
      TPROJ_SUPPORT_SQUARES)));
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `y:int`) THEN
  TRY(DISCH_THEN(X_CHOOSE_TAC `a:int`)) THEN CONJ_TAC THENL
   [EXISTS_TAC `&8 + &16 * y:int` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC;
    tac `128` `e + a + &1:int` THEN INT_ARITH_TAC;
    EXISTS_TAC `&2 + &4 * y:int` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC;
    tac `128` `e + a:int` THEN INT_ARITH_TAC;
    EXISTS_TAC `&1 + &2 * y:int` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC;
    tac `32` `&4 * e + a:int` THEN INT_ARITH_TAC;
    EXISTS_TAC `&4 + &8 * y:int` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN INT_ARITH_TAC;
    tac `128` `&2 * y pow 2 + &2 * y + e:int` THEN CONV_TAC INT_RING]);;

let TRSC_SUPPORT_GROWTH = prove
 (`(!k. ~(dweil_s 32 (tunnell_vector (&0)) k = Cx(&0))
        ==> (k == &0) (mod &2) /\
            !d. 1 <= d /\ (&d:int == k pow 2) (mod &128) ==> 128 <= d) /\
   (!k. ~(dweil_s 32 (tunnell_vector (&4)) k = Cx(&0))
        ==> (k == &0) (mod &2) /\
            !d. 1 <= d /\ (&d:int == k pow 2) (mod &128) ==> 16 <= d) /\
   (!k. ~(dweil_s 32 (tunnell_vector (-- &4)) k = Cx(&0))
        ==> (k == &0) (mod &2) /\
            !d. 1 <= d /\ (&d:int == k pow 2) (mod &128) ==> 16 <= d) /\
   (!k. ~(dweil_s 32 (tunnell_vector (&2)) k = Cx(&0))
        ==> (k == &0) (mod &2) /\
            !d. 1 <= d /\ (&d:int == k pow 2) (mod &128) ==> 4 <= d) /\
   (!k. ~(dweil_s 32 (tunnell_vector (&8)) k = Cx(&0))
        ==> (k == &0) (mod &2) /\
            !d. 1 <= d /\ (&d:int == k pow 2) (mod &128) ==> 64 <= d)`,
  MESON_TAC[TUNNELL_VECTOR_SUPPORT; TRSC_SUPPORT_ORDERS]);;

(* ------------------------------------------------------------------------- *)
(* Growth of the even components. For even k the component f_k has no        *)
(* principal part, and its expansion begins at q^m if every d >= 1 with      *)
(* d = k^2 (mod 128) is at least m; so f_k / q^m is bounded at +i oo,        *)
(* q = exp(2 pi i z / 128). The same holds for a combination of the f_k      *)
(* with coefficients supported on such classes, in particular for the sums   *)
(* of the (S w_j)(k) f_k.                                                    *)
(* ------------------------------------------------------------------------- *)

let TRSC_EVEN_COMPONENT_BOUND = prove
 (`!d0 r f t k m.
        tunnell_trace_form d0 r f t /\ (k == &0) (mod &2) /\
        (!d. 1 <= d /\ (&d:int == k pow 2) (mod &128) ==> m <= d)
        ==> ?B. eventually (\z. norm(f k z / nome (&128) z pow m) <= B)
                           at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    MATCH_MP TUNNELL_TRACE_FORM_COEFFICIENTS) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:int->complex` STRIP_ASSUME_TAC o
    MATCH_MP TRSC_TRACE_FORM_SUMS) THEN
  MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
  MAP_EVERY EXISTS_TAC
   [`&128`;
    `\n. if n + m = 0 then Cx(&0) else (t:num->int->complex) (n + m) k`;
    `&0`] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&128`; `(f:int->complex->complex) k`;
    `\n. if n = 0 then Cx(&0) else (t:num->int->complex) n k`;
    `&0`; `m:num`] QSERIES_DIV_NOME_POW) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`; `z:complex`]) THEN
    ASM_SIMP_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TRSC_SERIES_FROM_1) THEN REWRITE_TAC[];
    ASM_SMT_TAC[]]);;

let TRSC_CUSP_SUM_BOUND = prove
 (`!d0 r f t j m.
        tunnell_trace_form d0 r f t /\
        (!k. ~(dweil_s 32 (tunnell_vector j) k = Cx(&0))
             ==> (k == &0) (mod &2) /\
                 !d. 1 <= d /\ (&d:int == k pow 2) (mod &128) ==> m <= d)
        ==> ?B. eventually
                 (\z. norm(vsum (0..63)
                                (\k. dweil_s 32 (tunnell_vector j) (&k) *
                                     f (&k) z) /
                           nome (&128) z pow m) <= B)
                 at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[complex_div; GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG; GSYM COMPLEX_MUL_ASSOC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `dweil_s 32 (tunnell_vector j) (&k) = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; EVENTUALLY_BOUNDED_CONST] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN
  ASM_SIMP_TAC[EVENTUALLY_BOUNDED_CONST; GSYM complex_div;
    TRSC_EVEN_COMPONENT_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* Bounds at +i oo: a function that agrees on the upper half-plane with an   *)
(* eventually bounded function is eventually bounded; a bound for            *)
(* y(w) / exp(2 pi i w / k)^m passes to y(a z + b) / exp(2 pi i z / h) if    *)
(* a > 0, b is real and m a h = k, since the two denominators have the same  *)
(* absolute value; and exp(2 pi i z / 8) / eta(z)^3 tends to 1.              *)
(* ------------------------------------------------------------------------- *)

let TRSC_BOUNDED_TRANSFORM = prove
 (`!f g:complex->real^N.
        (!z. z IN upper_halfplane ==> f z = g z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ?B. eventually (\z. norm(g z) <= B) at_im_posinfinity`,
  ASM_SMT_TAC[EVENTUALLY_BOUNDED_EQ; EVENTUALLY_MONO;
    EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE]);;

let TRSC_AFFINE_GROWTH = prove
 (`!(y:complex->complex) k m a b h.
        &0 < a /\ Im b = &0 /\ ~(k = &0) /\ &m * a * h = k /\
        (?B. eventually (\w. norm(y w / nome k w pow m) <= B)
                        at_im_posinfinity)
        ==> ?B. eventually (\z. norm(y(Cx a * z + b) / nome h z) <= B)
                           at_im_posinfinity`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_TAC `B:real`))))) THEN
  EXISTS_TAC `B:real` THEN
  MP_TAC(ISPECL
   [`\w. norm((y:complex->complex) w / nome k w pow m) <= B`;
    `a:real`; `b:complex`] EVENTUALLY_AT_IM_POSINFINITY_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; NORM_NOME;
    GSYM REAL_EXP_N; IM_ADD; IM_MUL_CX; REAL_ADD_RID] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(h = &0)` MP_TAC THENL
   [ASM_SMT_TAC[];
    UNDISCH_TAC `&m * a * h = k` THEN UNDISCH_TAC `~(k = &0)` THEN
    CONV_TAC REAL_FIELD]);;

let TRSC_ETA_CUBE_LIM = prove
 (`((\z. nome (&8) z / modular_eta z pow 3) --> Cx(&1)) at_im_posinfinity`,
  X_CHOOSE_THEN `e:num->real` STRIP_ASSUME_TAC ETA_CUBE_QSERIES THEN
  MP_TAC(ISPECL
   [`&1`; `\z. modular_eta z pow 3 / nome (&8) z`; `\n. Cx((e:num->real) n)`;
    `&0`] QSERIES_LIMIT) THEN
  ASM_REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_INV_DIV] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_INV_1] THEN
  MATCH_MP_TAC LIM_COMPLEX_INV THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The quotient K = F / eta^3 along the maps to the cusps. For j c = 16 it   *)
(* is C sum_k (S w_j)(k) f_k(w) / eta(z)^3 at z / (c z + 1), with            *)
(* w = (c z + 1) / j = (c / j) z + 1 / j; if the expansions of the f_k on    *)
(* the support of S w_j begin at q^m with m c = 16 j, the sum is             *)
(* O(exp(2 pi i z / 8)), as eta(z)^3 is, and K(z / (c z + 1)) is bounded.    *)
(* At the cusp 0 the sum is taken at w = z / 16 and is                       *)
(* O(exp(2 pi i z / 16)), so that exp(2 pi i z / 16) K(-1 / z) is bounded.   *)
(* ------------------------------------------------------------------------- *)

let TRSC_ETA_QUOTIENT_CUSP_BOUND = prove
 (`!d0 r f t j c m.
        tunnell_trace_form d0 r f t /\ j * c = &16 /\
        &m * real_of_int c = &16 * real_of_int j /\
        (!k. ~(dweil_s 32 (tunnell_vector j) k = Cx(&0))
             ==> (k == &0) (mod &2) /\
                 !d. 1 <= d /\ (&d:int == k pow 2) (mod &128) ==> m <= d)
        ==> ?B. eventually
                 (\z. norm(tunnell_projection f
                             (z / (Cx(real_of_int c) * z + Cx(&1))) /
                           modular_eta(z / (Cx(real_of_int c) * z + Cx(&1)))
                           pow 3) <= B)
                 at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRSC_TRACE_FORM_AUTOMORPHIC) THEN
  MP_TAC(SPEC_ALL TUNNELL_PROJECTION_ETA_CUSP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:complex`) THEN
  SUBGOAL_THEN `real_of_int j * real_of_int c = &16` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_mul_th; int_of_num_th]; ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int j = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TRSC_BOUNDED_TRANSFORM THEN
  EXISTS_TAC
   `\z. C * (vsum (0..63)
                  (\k. dweil_s 32 (tunnell_vector j) (&k) *
                       (f:int->complex->complex) (&k)
                         (Cx(real_of_int c / real_of_int j) * z +
                          Cx(&1 / real_of_int j))) / nome (&8) z) *
            (nome (&8) z / modular_eta z pow 3)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(Cx(real_of_int c) * z + Cx(&1)) / Cx(real_of_int j) =
      Cx(real_of_int c / real_of_int j) * z + Cx(&1 / real_of_int j)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`&8`; `z:complex`] NOME_NZ) THEN
    MP_TAC(SPEC_ALL MODULAR_ETA_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[]] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN
  REWRITE_TAC[EVENTUALLY_BOUNDED_CONST] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\w. vsum (0..63)
                (\k. dweil_s 32 (tunnell_vector j) (&k) *
                     (f:int->complex->complex) (&k) w)`;
      `&128`; `m:num`; `real_of_int c / real_of_int j`;
      `Cx(&1 / real_of_int j)`; `&8`] TRSC_AFFINE_GROWTH) THEN
    REWRITE_TAC[IM_CX; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `real_of_int c / real_of_int j =
        (real_of_int j * real_of_int c) * inv(real_of_int j) pow 2`
      SUBST1_TAC THENL
       [UNDISCH_TAC `~(real_of_int j = &0)` THEN CONV_TAC REAL_FIELD;
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REWRITE_TAC[REAL_LT_POW_2; REAL_INV_EQ_0] THEN REAL_ARITH_TAC];
      UNDISCH_TAC `&m * real_of_int c = &16 * real_of_int j` THEN
      UNDISCH_TAC `~(real_of_int j = &0)` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[TRSC_CUSP_SUM_BOUND]];
    ASM_SIMP_TAC[LIM_IMP_EVENTUALLY_BOUNDED; TRSC_ETA_CUBE_LIM]]);;

let TRSC_ETA_QUOTIENT_INVERSION_BOUND = prove
 (`!d0 r f t.
        tunnell_trace_form d0 r f t
        ==> ?B. eventually
                 (\z. norm(nome (&16) z *
                           tunnell_projection f (--inv z) /
                           modular_eta(--inv z) pow 3) <= B)
                 at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRSC_TRACE_FORM_AUTOMORPHIC) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:complex` o
    MATCH_MP TUNNELL_PROJECTION_ETA_INVERSION) THEN
  MATCH_MP_TAC TRSC_BOUNDED_TRANSFORM THEN
  EXISTS_TAC
   `\z. C * (vsum (0..63)
                  (\k. dweil_s 32 (tunnell_vector (&0)) (&k) *
                       (f:int->complex->complex) (&k)
                         (Cx(&1 / &16) * z + Cx(&0))) / nome (&16) z) *
            (nome (&8) z / modular_eta z pow 3)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `Cx(&1 / &16) * z + Cx(&0) = z / Cx(&16)` SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `nome (&8) z = nome (&16) z pow 2` SUBST1_TAC THENL
     [REWRITE_TAC[NOME_POW; nome] THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`&16`; `z:complex`] NOME_NZ) THEN
    MP_TAC(SPEC_ALL MODULAR_ETA_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[]] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN
  REWRITE_TAC[EVENTUALLY_BOUNDED_CONST] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\w. vsum (0..63)
                (\k. dweil_s 32 (tunnell_vector (&0)) (&k) *
                     (f:int->complex->complex) (&k) w)`;
      `&128`; `128`; `&1 / &16`; `Cx(&0)`; `&16`] TRSC_AFFINE_GROWTH) THEN
    ASM_SMT_TAC[IM_CX; TRSC_CUSP_SUM_BOUND;
      TRSC_SUPPORT_GROWTH];
    ASM_SIMP_TAC[LIM_IMP_EVENTUALLY_BOUNDED; TRSC_ETA_CUBE_LIM]]);;

(* ------------------------------------------------------------------------- *)
(* The quotient R = F / H1 is u K, by H1 u = eta^3 with u(z) = t(z / 4).     *)
(* ------------------------------------------------------------------------- *)

let TRSC_H1_QUOTIENT = prove
 (`!f w. w IN upper_halfplane
         ==> tunnell_projection f w / tunnell_h1 w =
             fermat_t(w / Cx(&4)) *
             tunnell_projection f w / modular_eta w pow 3`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TUNNELL_H1_FERMAT) THEN
  MP_TAC(SPEC `w:complex` TUNNELL_H1_NONZERO) THEN
  MP_TAC(SPEC `w:complex` MODULAR_ETA_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Hence F / H1 at the cusps 0, 1/4, 1/8, 3/4 and 1/2. Along z / (4 z + 1),  *)
(* z / (8 z + 1) and z / (1 - 4 z) both u and K are bounded. At the cusp 0   *)
(* the function u(-1 / z) = s(z / 16) is O(exp(2 pi i z / 16)), which        *)
(* compensates the pole of K. At the cusp 1/2 the function K is bounded and  *)
(* u has a simple pole in exp(2 pi i z / 4).                                 *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_PROJECTION_QUOTIENT_CUSPS = prove
 (`!d0 r f t.
        tunnell_trace_form d0 r f t
        ==> (?B. eventually
                  (\z. norm(tunnell_projection f (--inv z) /
                            tunnell_h1 (--inv z)) <= B) at_im_posinfinity) /\
            (?B. eventually
                  (\z. norm(tunnell_projection f (z / (Cx(&4) * z + Cx(&1))) /
                            tunnell_h1 (z / (Cx(&4) * z + Cx(&1)))) <= B)
                  at_im_posinfinity) /\
            (?B. eventually
                  (\z. norm(tunnell_projection f (z / (Cx(&8) * z + Cx(&1))) /
                            tunnell_h1 (z / (Cx(&8) * z + Cx(&1)))) <= B)
                  at_im_posinfinity) /\
            (?B. eventually
                  (\z. norm(tunnell_projection f (z / (Cx(&1) - Cx(&4) * z)) /
                            tunnell_h1 (z / (Cx(&1) - Cx(&4) * z))) <= B)
                  at_im_posinfinity) /\
            (?B. eventually
                  (\z. norm(nome (&4) z *
                            tunnell_projection f (z / (Cx(&2) * z + Cx(&1))) /
                            tunnell_h1 (z / (Cx(&2) * z + Cx(&1)))) <= B)
                  at_im_posinfinity)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC TRSC_BOUNDED_TRANSFORM THENL
   [EXISTS_TAC
     `\z. (fermat_s(z / Cx(&16)) / (Cx(&2) * nome (&1) (z / Cx(&16)))) *
          Cx(&2) *
          (nome (&16) z *
           tunnell_projection f (--inv z) / modular_eta(--inv z) pow 3)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP HM16_INVERSION_IN_UPPER_HALFPLANE) THEN
      ASM_SIMP_TAC[TRSC_H1_QUOTIENT; FERMAT_T_QUARTER_INVERSION;
                   TRSC_NOME_DIV_16] THEN
      MP_TAC(SPECL [`&16`; `z:complex`] NOME_NZ) THEN
      MP_TAC(SPEC `--inv z` MODULAR_ETA_NONZERO) THEN
      CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[]] THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN EXISTS_TAC `Cx(&1)` THEN
      MP_TAC(ISPECL
       [`\z. fermat_s z / (Cx(&2) * nome (&1) z)`; `Cx(&1)`; `&16`]
       HM16_LIM_DIV) THEN
      REWRITE_TAC[HM16_FERMAT_S_LIM; REAL_OF_NUM_LT; ARITH];
      ASM_SIMP_TAC[EVENTUALLY_BOUNDED_COMPLEX_MUL; EVENTUALLY_BOUNDED_CONST;
        TRSC_ETA_QUOTIENT_INVERSION_BOUND]];
    EXISTS_TAC
     `\z. fermat_t(z / (Cx(&4) * z + Cx(&1)) / Cx(&4)) *
          tunnell_projection f (z / (Cx(&4) * z + Cx(&1))) /
          modular_eta(z / (Cx(&4) * z + Cx(&1))) pow 3`;
    EXISTS_TAC
     `\z. fermat_t(z / (Cx(&8) * z + Cx(&1)) / Cx(&4)) *
          tunnell_projection f (z / (Cx(&8) * z + Cx(&1))) /
          modular_eta(z / (Cx(&8) * z + Cx(&1))) pow 3`;
    EXISTS_TAC
     `\z. fermat_t(z / (Cx(&1) - Cx(&4) * z) / Cx(&4)) *
          tunnell_projection f (z / (Cx(&1) - Cx(&4) * z)) /
          modular_eta(z / (Cx(&1) - Cx(&4) * z)) pow 3`;
    EXISTS_TAC
     `\z. (nome (&4) z * fermat_t(z / (Cx(&2) * z + Cx(&1)) / Cx(&4))) *
          tunnell_projection f (z / (Cx(&2) * z + Cx(&1))) /
          modular_eta(z / (Cx(&2) * z + Cx(&1))) pow 3`] THEN
  (CONJ_TAC THENL
    [ASM_SMT_TAC[TRSC_H1_QUOTIENT; G16_LOWER_UNIPOTENT;
       HM16_LOWER_UNIPOTENT_NEG; COMPLEX_MUL_ASSOC];
     REWRITE_TAC[]]) THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN
  SIMP_TAC[LIM_IMP_EVENTUALLY_BOUNDED; FERMAT_T_QUARTER_CUSPS] THEN
  MAP_EVERY (fun (j,c,m) -> MP_TAC(SPECL
   [`d0:num`; `r:int`; `f:int->complex->complex`; `t:num->int->complex`;
    j; c; m] TRSC_ETA_QUOTIENT_CUSP_BOUND))
   [`&8:int`,`&2:int`,`64`; `-- &4:int`,`-- &4:int`,`16`;
    `&2:int`,`&8:int`,`4`; `&4:int`,`&4:int`,`16`] THEN
  ASM_REWRITE_TAC[TRSC_SUPPORT_GROWTH; int_of_num_th; int_neg_th] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SIMP_TAC[CX_NEG; COMPLEX_RING
   `--Cx(&4) * z + Cx(&1) = Cx(&1) - Cx(&4) * z`]);;
