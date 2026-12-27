(* ========================================================================= *)
(* The scalar projection of a vector valued modular form of weight 3/2 for   *)
(* the Weil representation of (Z/64, x^2/128), and its laws at the cusps of  *)
(* Gamma_0(16).                                                              *)
(*                                                                           *)
(* Let f = (f_h), h modulo 64, be a vector of functions on the upper         *)
(* half-plane with the two laws of a form of weight 3/2 for the Weil         *)
(* representation of the discriminant form (Z/64, x^2/128), that is,         *)
(* dweil_automorphic 32 (&3) f of Modular/weil_representation.ml: with       *)
(* e(x) = exp(2 pi i x) and the principal square root csqrt,                 *)
(*                                                                           *)
(*   f_h(z + 1) = e(h^2/128) f_h(z),                                         *)
(*   f_h(-1/z)  = csqrt(z)^3 (S f(z))(h),                                    *)
(*   (S v)(h)   = e(-1/8)/8 sum_{k = 0}^{63} e(-h k/64) v(k)                 *)
(*                                                                           *)
(* (S is dweil_s 32). Its scalar projection is the function                  *)
(*                                                                           *)
(*   F(z) = (1/2) sum_{h = 0}^{63} chi4(h) f_h(16 z)                         *)
(*                                                                           *)
(* with the odd character chi4 modulo 4. The definitions:                    *)
(*                                                                           *)
(*   dirichlet_chi4 h         1, -1, 0 for h = 1, 3 (mod 4) and for even h   *)
(*   tunnell_vector j h       w_j(h) = chi4(h) e(j h^2/128), the vector chi4 *)
(*                            moved by the j-th power of the operator T, for *)
(*                            an integer j of either sign                    *)
(*   tunnell_projection f z   F(z)                                           *)
(*   tunnell_trace_form d0 r f t                                             *)
(*                            f is a weakly holomorphic form of weight 3/2   *)
(*                            for this Weil representation, d0 = 7 (mod 8),  *)
(*                            r^2 = -d0 (mod 128), and for all h             *)
(*                              f_h(z) = p_h e(-d0 z/128) +                  *)
(*                                       sum_{d >= 1} t d h e(d z/128)       *)
(*                            with p_h = i sqrt(d0), -i sqrt(d0), 0 for      *)
(*                            h = r, h = -r (mod 64) and otherwise           *)
(*                                                                           *)
(* The theorems (f has the two laws, z is in the upper half-plane, and the   *)
(* sums over k are over k = 0, ..., 63):                                     *)
(*   TUNNELL_VECTOR_SUPPORT: (S w_0)(k) = 0 unless k = 16 (mod 32);          *)
(*     (S w_4)(k) = 0 and (S w_-4)(k) = 0 unless k = 4 (mod 8);              *)
(*     (S w_2)(k) = 0 unless k = 2 (mod 4); (S w_8)(k) = 0 unless            *)
(*     k = 8 (mod 16).                                                       *)
(*   TUNNELL_PROJECTION_TRANSLATION: F(z + 1) = e(1/8) F(z).                 *)
(*   TUNNELL_PROJECTION_INVERSION: at the cusp 0,                            *)
(*       F(-1/z) = csqrt(z/16)^3 (1/2) sum_k (S w_0)(k) f_k(z/16).           *)
(*   TUNNELL_PROJECTION_CUSP: for integers j, c with j c = 16 and            *)
(*     w = (c z + 1)/j, at the cusp 1/c,                                     *)
(*       F(z/(c z + 1)) = csqrt(w)^3 (1/2) sum_k (S w_j)(k) f_k(w).          *)
(*   TUNNELL_PROJECTION_ETA_INVERSION, TUNNELL_PROJECTION_ETA_CUSP: for the  *)
(*     quotient K = F / eta^3 by the cube of Dedekind's eta function no      *)
(*     square root is left: with constants C,                                *)
(*       K(-1/z)        = C sum_k (S w_0)(k) f_k(z/16) / eta(z)^3,           *)
(*       K(z/(c z + 1)) = C sum_k (S w_j)(k) f_k(w) / eta(z)^3.              *)
(*   TUNNELL_PROJECTION_ETA_INVARIANT: K(g z) = K(z) for g in Gamma_0(16),   *)
(*     that is, F has the multiplier system of eta^3 on Gamma_0(16).         *)
(*                                                                           *)
(* Method. For w in the upper half-plane, an integer j and any vector v,     *)
(*                                                                           *)
(*   sum_h v(h) f_h(j - 1/w) = csqrt(w)^3 sum_k (S v_j)(k) f_k(w),           *)
(*   v_j(h) = v(h) e(j h^2/128)                                              *)
(*                                                                           *)
(* (TPROJ_DWEIL_DICTIONARY, proved for every module Z/2N and every weight    *)
(* k/2, with 4N for 128 and k for 3): the translations give                  *)
(* f_h(j - 1/w) = e(j h^2/128) f_h(-1/w), the law under the inversion gives  *)
(* f_h(-1/w), and the kernel e(-h k/64) of S is symmetric                    *)
(* (TPROJ_DWEIL_S_PAIRING). The two dictionaries are the cases               *)
(* 16 z/(c z + 1) = j - 1/w, w = (c z + 1)/j, and 16 (-1/z) = 0 - 1/w,       *)
(* w = z/16, of v = chi4.                                                    *)
(*                                                                           *)
(* The supports come from the vanishing criterion DWEIL_S_SHIFT_ZERO: if     *)
(* v(h + a) = -v(h) for all h then (S v)(k) = 0 unless e(-a k/64) = -1, that *)
(* is, unless a k = 32 (mod 64). Now w_0(h + 2) = -w_0(h), and               *)
(* w_j(h + a) = -w_j(h) if j a = 32 (mod 64) and 4 divides a                 *)
(* (TUNNELL_VECTOR_SHIFT): both sides are 0 for even h, and for odd h the    *)
(* number j (h + a)^2 - j h^2 = j a (2 h + a) is 64 modulo 128.              *)
(*                                                                           *)
(* Dedekind's functional equation gives eta(z/(c z + 1)) = E csqrt(w) eta(z) *)
(* and eta(-1/z) = E csqrt(z/16) eta(z) with constants E (TPROJ_ETA_CUSP,    *)
(* TPROJ_ETA_INVERSION), because csqrt(-i a w) = sqrt(a) e(-1/8) csqrt(w)    *)
(* for a > 0; so the square roots cancel in K.                               *)
(*                                                                           *)
(* The invariance is the criterion GAMMA0_16_INVARIANT of                    *)
(* Modular/gamma0_16.ml: with L z = z/(4 z + 1), the functions K, K o L,     *)
(* K o L^2 and K o L^-1 have the period 1, and K(z/(16 z + 1)) = K(z). The   *)
(* periods: z |-> z + 1 moves w = (c z + 1)/j to w + c/j, and on the         *)
(* supports the factors e(k^2/128) for k = 4 (mod 8) and e(4 k^2/128) for    *)
(* k = 2 (mod 4) are e(1/8), the factor of eta^3 (the square of an odd       *)
(* number is 1 modulo 8). At the cusp 0 the function z |-> K(-1/z) has the   *)
(* period 16, since k^2 = 0 (mod 128) for k = 16 (mod 32), and               *)
(* z/(16 z + 1) = -1/w for w = -1/z - 16.                                    *)
(*                                                                           *)
(* Sources: M. Eichler and D. Zagier, The Theory of Jacobi Forms (Progress   *)
(* in Mathematics 55, 1985), section 5, for the passage between the vector   *)
(* valued forms for the module Z/2N and scalar forms of half-integral        *)
(* weight; R. E. Borcherds, Automorphic forms with singularities on          *)
(* Grassmannians (Inventiones mathematicae 132, 1998), section 4, for the    *)
(* Weil representation and vector valued modular forms; T. M. Apostol,       *)
(* Modular Functions and Dirichlet Series in Number Theory, chapter 3, for   *)
(* Dedekind's functional equation. The names refer to the form of weight     *)
(* 3/2 of J. B. Tunnell, A classical Diophantine problem and modular forms   *)
(* of weight 3/2 (Inventiones mathematicae 72, 1983), the generating series  *)
(* of the numbers tunnell_sum (8 k + 1) of Congruent/tunnelltheta.ml.        *)
(* ========================================================================= *)

needs "Modular/gamma0_16.ml";;
needs "Modular/weil_representation.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The character, the vectors, the projection, and forms with a given        *)
(* principal part.                                                           *)
(* ------------------------------------------------------------------------- *)

let dirichlet_chi4 = new_definition
 `dirichlet_chi4 (h:int) =
        if (h == &1) (mod &4) then Cx(&1)
        else if (h == &3) (mod &4) then --Cx(&1)
        else Cx(&0)`;;

let tunnell_vector = new_definition
 `tunnell_vector (j:int) (h:int) =
        dirichlet_chi4 h *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(j * h pow 2) / &128))`;;

let tunnell_projection = new_definition
 `tunnell_projection (f:int->complex->complex) (z:complex) =
        vsum (0..63) (\j. dirichlet_chi4 (&j) * f (&j) (Cx(&16) * z)) /
        Cx(&2)`;;

let tunnell_trace_form = new_definition
 `tunnell_trace_form (d0:num) (r:int) (f:int->complex->complex)
                     (t:num->int->complex) <=>
        (d0 == 7) (mod 8) /\ (r pow 2 == -- &d0) (mod &128) /\
        dweil_weak_form 32 (&3) f /\
        !h z. z IN upper_halfplane
              ==> ((\d. t d h *
                        cexp(Cx(&2) * Cx pi * ii * Cx(&d / &128) * z))
                   sums
                   (f h z -
                    (if (h == r) (mod &64)
                     then ii * Cx(sqrt(&d0))
                     else if (h == --r) (mod &64)
                     then --(ii * Cx(sqrt(&d0)))
                     else Cx(&0)) *
                    cexp(--(Cx(&2) * Cx pi * ii * Cx(&d0 / &128) * z))))
                  (from 1)`;;

(* ------------------------------------------------------------------------- *)
(* Residues modulo 2 and 4, and the square of an odd integer modulo 8.       *)
(* ------------------------------------------------------------------------- *)

let TPROJ_PARITY = prove
 (`!x:int. ?y. x = &2 * y \/ x = &2 * y + &1`,
  MATCH_ACCEPT_TAC CONGRUENCE_SUBGROUP_0_16_CUSPS_PARITY);;

let TPROJ_MOD_4 = prove
 (`!x:int. ?y. x = &4 * y \/ x = &4 * y + &1 \/
               x = &4 * y + &2 \/ x = &4 * y + &3`,
  GEN_TAC THEN EXISTS_TAC `x div &4` THEN
  ASM_SMT_TAC[]);;

let TPROJ_ODD_SQUARE = prove
 (`!x:int. (x == &1) (mod &2) ==> (x pow 2 == &1) (mod &8)`,
  GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  X_CHOOSE_THEN `m:int` DISJ_CASES_TAC (SPEC `d:int` TPROJ_PARITY) THENL
   [EXISTS_TAC `&2 * m pow 2 + m:int`;
    EXISTS_TAC `&2 * m pow 2 + &3 * m + &1:int`] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The character chi4: its values, the period 4, the shift by 2, and its     *)
(* support.                                                                  *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHI4_VALUES = prove
 (`!m. dirichlet_chi4(&4 * m) = Cx(&0) /\
       dirichlet_chi4(&4 * m + &1) = Cx(&1) /\
       dirichlet_chi4(&4 * m + &2) = Cx(&0) /\
       dirichlet_chi4(&4 * m + &3) = --Cx(&1)`,
  REWRITE_TAC[dirichlet_chi4; GSYM INT_REM_EQ; INT_REM_MUL_ADD;
              INT_REM_MUL] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let DIRICHLET_CHI4_CONG = prove
 (`!h k. (h == k) (mod &4) ==> dirichlet_chi4 h = dirichlet_chi4 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_chi4] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (INTEGER_RULE
   `(h:int == k) (mod n) ==> !a. (h == a) (mod n) <=> (k == a) (mod n)`)
   th]));;

let DIRICHLET_CHI4_ADD_2 = prove
 (`!h. dirichlet_chi4(h + &2) = --dirichlet_chi4 h`,
  GEN_TAC THEN
  X_CHOOSE_THEN `m:int` (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
   (SPEC `h:int` TPROJ_MOD_4) THEN
  REWRITE_TAC[INT_ARITH
   `(&4 * m + &1) + &2:int = &4 * m + &3 /\
    (&4 * m + &2) + &2:int = &4 * (m + &1) /\
    (&4 * m + &3) + &2:int = &4 * (m + &1) + &1`] THEN
  REWRITE_TAC[DIRICHLET_CHI4_VALUES; COMPLEX_NEG_NEG; COMPLEX_NEG_0]);;

let DIRICHLET_CHI4_NONZERO = prove
 (`!h. ~(dirichlet_chi4 h = Cx(&0)) ==> (h == &1) (mod &2)`,
  GEN_TAC THEN
  X_CHOOSE_THEN `m:int` (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
   (SPEC `h:int` TPROJ_MOD_4) THEN
  REWRITE_TAC[DIRICHLET_CHI4_VALUES] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[int_congruent] THENL
   [EXISTS_TAC `&2 * m:int`; EXISTS_TAC `&2 * m + &1:int`] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Values of the additive characters: e(16/128) = e(1/8), e(64/128) = -1 and *)
(* e(32/64) = -1; so e(a/128) = -e(b/128) if a = b + 64 (mod 128).           *)
(* ------------------------------------------------------------------------- *)

let TPROJ_CEXP_VALUES = prove
 (`cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&16) / &128)) =
   cexp(Cx pi * ii / Cx(&4)) /\
   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&64) / &128)) = --Cx(&1) /\
   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&32) / &64)) = --Cx(&1)`,
  REWRITE_TAC[GSYM CEXP_II_PI; int_of_num_th; CX_DIV] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD);;

let TPROJ_CEXP_HALF = prove
 (`!a b. (a == b + &64) (mod &128)
         ==> cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a / &128)) =
             --cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int b / &128))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP DWEIL_CEXP_CONG) THEN
  REWRITE_TAC[DWEIL_CEXP_ADD; TPROJ_CEXP_VALUES; COMPLEX_MUL_RNEG;
              COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The vectors w_j(h) = chi4(h) e(j h^2/128): w_0 = chi4, the period 64,     *)
(* w_16 = e(1/8) chi4, and the shift relation w_j(h + a) = -w_j(h) for       *)
(* j a = 32 (mod 64) and a divisible by 4.                                   *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_VECTOR_0 = prove
 (`!h. tunnell_vector (&0) h = dirichlet_chi4 h`,
  REWRITE_TAC[tunnell_vector; INT_MUL_LZERO; DWEIL_CEXP_0;
              COMPLEX_MUL_RID]);;

let TUNNELL_VECTOR_PERIODIC = prove
 (`!j h. tunnell_vector j (h + &64) = tunnell_vector j h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tunnell_vector] THEN BINOP_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHI4_CONG THEN CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC DWEIL_CEXP_CONG THEN CONV_TAC INTEGER_RULE]);;

let TUNNELL_VECTOR_16 = prove
 (`!h. tunnell_vector (&16) h = cexp(Cx pi * ii / Cx(&4)) * dirichlet_chi4 h`,
  ASM_SMT_TAC[tunnell_vector; COMPLEX_MUL_RZERO;
    COMPLEX_MUL_SYM; TPROJ_CEXP_VALUES; DWEIL_CEXP_CONG; TPROJ_ODD_SQUARE;
    DIRICHLET_CHI4_NONZERO]);;

let TUNNELL_VECTOR_SHIFT = prove
 (`!j a h. (j * a == &32) (mod &64) /\ (a == &0) (mod &4)
           ==> tunnell_vector j (h + a) = --tunnell_vector j h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tunnell_vector] THEN
  SUBGOAL_THEN `dirichlet_chi4(h + a) = dirichlet_chi4 h` SUBST1_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHI4_CONG THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`&4:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `dirichlet_chi4 h = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_NEG_0] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP DIRICHLET_CHI4_NONZERO) THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_RNEG] THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC TPROJ_CEXP_HALF THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[int_congruent; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `t:int` THEN DISCH_TAC THEN
  X_GEN_TAC `s:int` THEN DISCH_TAC THEN
  X_GEN_TAC `d:int` THEN DISCH_TAC THEN
  EXISTS_TAC `d + s + t + &2 * t * d + &2 * t * s:int` THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The supports of the five transforms S w_j, by the vanishing criterion     *)
(* DWEIL_S_SHIFT_ZERO: w_j(h + a) = -w_j(h) for all h, and -e(-a k/64) = 1   *)
(* only if a k = 32 (mod 64).                                                *)
(* ------------------------------------------------------------------------- *)

let TPROJ_SHIFT_KERNEL = prove
 (`!n. ~((n == &32) (mod &64))
       ==> ~(--Cx(&1) *
             cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int n / &64))) =
             Cx(&1))`,
  GEN_TAC THEN SIMP_TAC[CONTRAPOS_THM; GSYM DWEIL_CEXP_NEG;
    GSYM DWEIL_CEXP_ADD; GSYM(CONJUNCT2(CONJUNCT2 TPROJ_CEXP_VALUES));
    DWEIL_CEXP_EQ_1; ARITH_EQ; int_divides; int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN EXISTS_TAC `--x:int` THEN
  ASM_INT_ARITH_TAC);;

let TPROJ_SHIFT_SUPPORT = prove
 (`!j a k. (!h. tunnell_vector j (h + a) = --tunnell_vector j h) /\
           ~((a * k == &32) (mod &64))
           ==> dweil_s 32 (tunnell_vector j) k = Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DWEIL_S_SHIFT_ZERO THEN
  ASM_SMT_TAC[TUNNELL_VECTOR_PERIODIC; TPROJ_SHIFT_KERNEL; COMPLEX_MUL_LNEG;
    COMPLEX_MUL_LID]);;

let TUNNELL_VECTOR_SUPPORT = prove
 (`(!k. ~((k == &16) (mod &32))
        ==> dweil_s 32 (tunnell_vector (&0)) k = Cx(&0)) /\
   (!k. ~((k == &4) (mod &8))
        ==> dweil_s 32 (tunnell_vector (&4)) k = Cx(&0)) /\
   (!k. ~((k == &4) (mod &8))
        ==> dweil_s 32 (tunnell_vector (-- &4)) k = Cx(&0)) /\
   (!k. ~((k == &2) (mod &4))
        ==> dweil_s 32 (tunnell_vector (&2)) k = Cx(&0)) /\
   (!k. ~((k == &8) (mod &16))
        ==> dweil_s 32 (tunnell_vector (&8)) k = Cx(&0))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TPROJ_SHIFT_SUPPORT THENL
   [EXISTS_TAC `&2:int`; EXISTS_TAC `&8:int`; EXISTS_TAC `&8:int`;
    EXISTS_TAC `&16:int`; EXISTS_TAC `&4:int`] THEN
  (CONJ_TAC THENL
    [ASM_SMT_TAC[TUNNELL_VECTOR_0; DIRICHLET_CHI4_ADD_2; TUNNELL_VECTOR_SHIFT;
      INT_REM_EQ];
     POP_ASSUM MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM; int_congruent] THEN
     MATCH_MP_TAC MONO_EXISTS THEN INT_ARITH_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The translations of a vector with the two laws for N = 32, and the law of *)
(* the projection under z |-> z + 1: only the odd classes h enter, and for   *)
(* them 16 h^2 = 16 (mod 128).                                               *)
(* ------------------------------------------------------------------------- *)

let TPROJ_TRANSLATION = prove
 (`!f h n z.
        dweil_automorphic 32 (&3) f /\ z IN upper_halfplane
        ==> f h (z + Cx(real_of_int n)) =
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(n * h pow 2) / &128)) *
            f h z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`32`; `&3:int`; `f:int->complex->complex`; `h:int`; `n:int`;
                `z:complex`] DWEIL_AUTOMORPHIC_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let TUNNELL_PROJECTION_TRANSLATION = prove
 (`!f z. dweil_automorphic 32 (&3) f /\ z IN upper_halfplane
         ==> tunnell_projection f (z + Cx(&1)) =
             cexp(Cx pi * ii / Cx(&4)) * tunnell_projection f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tunnell_projection] THEN
  SUBGOAL_THEN `Cx(&16) * z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&16) * (z + Cx(&1)) = Cx(&16) * z + Cx(real_of_int(&16))`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_of_num_th] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[TPROJ_TRANSLATION] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `a = c * b ==> a / Cx(&2) = c * b / Cx(&2)`) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPEC `&k:int` TUNNELL_VECTOR_16) THEN
  REWRITE_TAC[tunnell_vector] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The kernel e(-j h/2N) of S is symmetric: the sum of the v(h) (S w)(h)     *)
(* over h = 0, ..., 2N - 1 is the sum of the (S v)(k) w(k).                  *)
(* ------------------------------------------------------------------------- *)

let TPROJ_DWEIL_S_PAIRING = prove
 (`!N v w. vsum (0..2 * N - 1) (\h. v(&h) * dweil_s N w (&h)) =
           vsum (0..2 * N - 1) (\k. dweil_s N v (&k) * w(&k))`,
  REPEAT GEN_TAC THEN SIMP_TAC[dweil_s; GSYM VSUM_COMPLEX_LMUL;
    GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
  GEN_REWRITE_TAC RAND_CONV [VSUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `h:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBST1_TAC(SPECL [`&h:int`; `&k:int`] INT_MUL_SYM) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The dictionary. For a vector f with the two laws of weight k/2 for the    *)
(* module Z/2N, a point w of the upper half-plane, an integer j and any      *)
(* vector v,                                                                 *)
(*                                                                           *)
(*   sum_h v(h) f_h(j - 1/w) = csqrt(w)^k sum_i (S v_j)(i) f_i(w),           *)
(*   v_j(h) = v(h) e(j h^2/4N)                                               *)
(*                                                                           *)
(* (h and i from 0 to 2N - 1): f_h(j - 1/w) = e(j h^2/4N) f_h(-1/w) by the   *)
(* translations, f_h(-1/w) = csqrt(w)^k (S f(w))(h) by the law under the     *)
(* inversion, and the kernel of S is symmetric. The case N = 32, k = 3,      *)
(* v = chi4 is the dictionary for the projection.                            *)
(* ------------------------------------------------------------------------- *)

let TPROJ_NEG_INV_IN_UPPER_HALFPLANE = prove
 (`!w. w IN upper_halfplane ==> --inv w IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; REAL_NEG_GT0;
              IM_COMPLEX_INV_LT_0]);;

let TPROJ_DWEIL_DICTIONARY = prove
 (`!N k f (v:int->complex) j w.
        dweil_automorphic N k f /\ w IN upper_halfplane
        ==> vsum (0..2 * N - 1)
                 (\h. v(&h) * f (&h) (Cx(real_of_int j) - inv w)) =
            complex_zpow (csqrt w) k *
            vsum (0..2 * N - 1)
                 (\i. dweil_s N
                        (\h. v h *
                             cexp(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int(j * h pow 2) / &(4 * N))))
                        (&i) *
                      f (&i) w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TPROJ_NEG_INV_IN_UPPER_HALFPLANE) THEN
  REWRITE_TAC[COMPLEX_RING `a - b:complex = --b + a`] THEN
  MP_TAC(ISPECL [`N:num`; `k:int`; `f:int->complex->complex`]
    DWEIL_AUTOMORPHIC_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [CONJUNCT2(CONJUNCT2(REWRITE_RULE[dweil_automorphic] th))]) THEN
  MP_TAC(ISPECL
   [`N:num`;
    `\h. (v:int->complex) h *
         cexp(Cx(&2) * Cx pi * ii *
              Cx(real_of_int(j * h pow 2) / &(4 * N)))`;
    `\i:int. (f:int->complex->complex) i w`]
   TPROJ_DWEIL_S_PAIRING) THEN
  ASM_SMT_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG; VSUM_EQ_NUMSEG;
    COMPLEX_MUL_AC]);;

let TPROJ_DICTIONARY = prove
 (`!f j w.
        dweil_automorphic 32 (&3) f /\ w IN upper_halfplane
        ==> vsum (0..63)
                 (\h. dirichlet_chi4 (&h) *
                      f (&h) (Cx(real_of_int j) - inv w)) =
            csqrt w pow 3 *
            vsum (0..63)
                 (\k. dweil_s 32 (tunnell_vector j) (&k) * f (&k) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`32`; `&3:int`; `f:int->complex->complex`; `dirichlet_chi4`; `j:int`;
    `w:complex`] TPROJ_DWEIL_DICTIONARY) THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_NUM] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM tunnell_vector; ETA_AX] THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cusp 0: 16 (-1/z) = 0 - 1/w with w = z/16.                            *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_PROJECTION_INVERSION = prove
 (`!f z. dweil_automorphic 32 (&3) f /\ z IN upper_halfplane
         ==> tunnell_projection f (--inv z) =
             csqrt(z / Cx(&16)) pow 3 *
             vsum (0..63)
                  (\k. dweil_s 32 (tunnell_vector (&0)) (&k) *
                       f (&k) (z / Cx(&16))) / Cx(&2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tunnell_projection] THEN
  SUBGOAL_THEN `z / Cx(&16) IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&16) * --inv z = Cx(real_of_int(&0)) - inv(z / Cx(&16))`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_of_num_th; COMPLEX_INV_DIV] THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[TPROJ_DICTIONARY] THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The cusps 1/c for integers j c = 16: with w = (c z + 1)/j, a point of the *)
(* upper half-plane, 16 z/(c z + 1) = j - 1/w.                               *)
(* ------------------------------------------------------------------------- *)

let TPROJ_CUSP_ARGUMENT = prove
 (`!j c z. &0 < j * c /\ z IN upper_halfplane
           ==> (Cx(real_of_int c) * z + Cx(&1)) / Cx(real_of_int j)
               IN upper_halfplane`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX;
              REAL_ADD_RID; int_lt; int_mul_th; int_of_num_th] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `real_of_int j = &0` THENL
   [UNDISCH_TAC `&0 < real_of_int j * real_of_int c` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(real_of_int c * Im z) / real_of_int j =
    ((real_of_int j * real_of_int c) * Im z) * inv(real_of_int j) pow 2`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_POW_2; REAL_INV_EQ_0]]);;

let TUNNELL_PROJECTION_CUSP = prove
 (`!f j c z.
       dweil_automorphic 32 (&3) f /\ z IN upper_halfplane /\ j * c = &16
       ==> tunnell_projection f (z / (Cx(real_of_int c) * z + Cx(&1))) =
           csqrt((Cx(real_of_int c) * z + Cx(&1)) / Cx(real_of_int j)) pow 3 *
           vsum (0..63)
                (\k. dweil_s 32 (tunnell_vector j) (&k) *
                     f (&k) ((Cx(real_of_int c) * z + Cx(&1)) /
                             Cx(real_of_int j))) / Cx(&2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tunnell_projection] THEN
  MP_TAC(SPEC_ALL TPROJ_CUSP_ARGUMENT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `Cx(&16) * z / (Cx(real_of_int c) * z + Cx(&1)) =
    Cx(real_of_int j) -
    inv((Cx(real_of_int c) * z + Cx(&1)) / Cx(real_of_int j))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `Cx(real_of_int j) * Cx(real_of_int c) = Cx(&16)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM CX_MUL; GSYM int_mul_th; int_of_num_th];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((Cx(real_of_int c) * z + Cx(&1)) / Cx(real_of_int j) = Cx(&0))`
    MP_TAC THENL
     [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_CX];
      CONV_TAC COMPLEX_FIELD];
    ASM_SIMP_TAC[TPROJ_DICTIONARY] THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Square roots. For a > 0 and w in the upper half-plane                     *)
(* csqrt(-i a w) = sqrt(a) e(-1/8) csqrt(w).                                 *)
(* ------------------------------------------------------------------------- *)

let TPROJ_CSQRT_LMUL = prove
 (`!a w. &0 < a ==> csqrt(Cx a * w) = Cx(sqrt a) * csqrt w`,
  ASM_SMT_TAC[CSQRT_UNIQUE; COMPLEX_POW_MUL; CSQRT; CX_POW; RE_MUL_CX;
    IM_MUL_CX; SQRT_POW_2; SQRT_POS_LT; CSQRT_PRINCIPAL; REAL_LT_MUL;
    REAL_LE_MUL]);;

let TPROJ_CSQRT_ROTATE = prove
 (`!a w. &0 < a /\ w IN upper_halfplane
         ==> csqrt(--ii * Cx a * w) =
             (Cx(sqrt a) * cexp(--(Cx pi * ii / Cx(&4)))) * csqrt w`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--ii * Cx a * w = Cx a * --ii * w` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[TPROJ_CSQRT_LMUL; CSQRT_NEG_II_MUL; COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Dedekind's eta function along the same maps: for integers j, c with       *)
(* j c > 0, and for the inversion,                                           *)
(*                                                                           *)
(*   eta(z/(c z + 1)) = E csqrt((c z + 1)/j) eta(z),                         *)
(*   eta(-1/z)        = E csqrt(z/16) eta(z)                                 *)
(*                                                                           *)
(* with constants E other than 0. In Dedekind's functional equation the      *)
(* automorphy factor of the matrix with the rows (1,0), (c,1) is             *)
(* csqrt(-i (c z + 1)) for c > 0 and csqrt(i (c z + 1)) for c < 0.           *)
(* ------------------------------------------------------------------------- *)

let TPROJ_ETA_MULTIPLIER = prove
 (`(!g. g IN group_carrier modular_group /\ &0 < g$2$1
        ==> ?E. ~(E = Cx(&0)) /\
                !z. z IN upper_halfplane
                    ==> modular_eta(fractional_linear g z) =
                        E * csqrt(--ii * automorphy_factor g z) *
                        modular_eta z) /\
   (!g. g IN group_carrier modular_group /\ g$2$1 < &0
        ==> ?E. ~(E = Cx(&0)) /\
                !z. z IN upper_halfplane
                    ==> modular_eta(fractional_linear g z) =
                        E * csqrt(ii * automorphy_factor g z) *
                        modular_eta z)`,
  MESON_TAC[MODULAR_ETA_FRACTIONAL_LINEAR; MODULAR_ETA_FRACTIONAL_LINEAR_NEG;
            CEXP_NZ]);;

let TPROJ_ETA_CUSP_LEMMA_1 = prove
 (`!s a j c E0.
      &0 < a /\ ~(real_of_int j = &0) /\ &0 < j * c /\
      s * Cx(real_of_int j) = --ii * Cx a /\ ~(E0 = Cx(&0)) /\
      (!z. z IN upper_halfplane
           ==> modular_eta(z / (Cx(real_of_int c) * z + Cx(&1))) =
               E0 * csqrt(s * (Cx(real_of_int c) * z + Cx(&1))) *
               modular_eta z)
      ==> ?E. ~(E = Cx(&0)) /\
              !z. z IN upper_halfplane
                  ==> modular_eta(z / (Cx(real_of_int c) * z + Cx(&1))) =
                      E *
                      csqrt((Cx(real_of_int c) * z + Cx(&1)) /
                            Cx(real_of_int j)) *
                      modular_eta z`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `E0 * Cx(sqrt a) * cexp(--(Cx pi * ii / Cx(&4)))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ENTIRE; CEXP_NZ; CX_INJ; SQRT_EQ_0] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `s * (Cx(real_of_int c) * z + Cx(&1)) =
    --ii * Cx a * (Cx(real_of_int c) * z + Cx(&1)) / Cx(real_of_int j)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `s * Cx(real_of_int j) = --ii * Cx a` THEN
    UNDISCH_TAC `~(real_of_int j = &0)` THEN
    REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[TPROJ_CSQRT_ROTATE; TPROJ_CUSP_ARGUMENT] THEN
    CONV_TAC COMPLEX_RING]);;

let TPROJ_ETA_CUSP = prove
 (`!j c. &0 < j * c
         ==> ?E. ~(E = Cx(&0)) /\
                 !z. z IN upper_halfplane
                     ==> modular_eta(z / (Cx(real_of_int c) * z + Cx(&1))) =
                         E *
                         csqrt((Cx(real_of_int c) * z + Cx(&1)) /
                               Cx(real_of_int j)) *
                         modular_eta z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [INT_MUL_POS_LT])
  THENL
   [MP_TAC(SPEC `ring_mat2 (&1) (&0) c (&1):int^2^2`
     (CONJUNCT1 TPROJ_ETA_MULTIPLIER));
    MP_TAC(SPEC `ring_mat2 (&1) (&0) c (&1):int^2^2`
     (CONJUNCT2 TPROJ_ETA_MULTIPLIER))] THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT;
                  FRACTIONAL_LINEAR_MAT2; automorphy_factor; int_of_num_th;
                  COMPLEX_MUL_LID; COMPLEX_ADD_RID] THEN
  (ANTS_TAC THENL [INT_ARITH_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `E0:complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TPROJ_ETA_CUSP_LEMMA_1 THENL
   [MAP_EVERY EXISTS_TAC [`--ii`; `real_of_int j`; `E0:complex`];
    MAP_EVERY EXISTS_TAC [`ii`; `--real_of_int j`; `E0:complex`]] THEN
  ASM_SMT_TAC[CX_NEG; COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG]);;

let TPROJ_ETA_INVERSION = prove
 (`?E. ~(E = Cx(&0)) /\
       !z. z IN upper_halfplane
           ==> modular_eta(--inv z) =
               E * csqrt(z / Cx(&16)) * modular_eta z`,
  EXISTS_TAC `Cx(sqrt(&16)) * cexp(--(Cx pi * ii / Cx(&4)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_ENTIRE; CEXP_NZ; CX_INJ; SQRT_EQ_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP MODULAR_ETA_INVERSION o
    REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  SUBGOAL_THEN `z / Cx(&16) IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `--ii * z = --ii * Cx(&16) * z / Cx(&16)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[TPROJ_CSQRT_ROTATE; REAL_ARITH `&0 < &16`;
      COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Hence the quotient of the projection by eta^3 along these maps: the       *)
(* square roots cancel.                                                      *)
(* ------------------------------------------------------------------------- *)

let TPROJ_ETA_QUOTIENT = prove
 (`!E s y e. ~(E = Cx(&0)) /\ ~(s = Cx(&0)) /\ ~(e = Cx(&0))
             ==> (s pow 3 * y / Cx(&2)) / (E * s * e) pow 3 =
                 inv(Cx(&2) * E pow 3) * y / e pow 3`,
  CONV_TAC COMPLEX_FIELD);;

let TUNNELL_PROJECTION_ETA_INVERSION = prove
 (`!f. dweil_automorphic 32 (&3) f
       ==> ?C. !z. z IN upper_halfplane
                   ==> tunnell_projection f (--inv z) /
                       modular_eta(--inv z) pow 3 =
                       C * vsum (0..63)
                                (\k. dweil_s 32 (tunnell_vector (&0)) (&k) *
                                     f (&k) (z / Cx(&16))) /
                       modular_eta z pow 3`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `E:complex` STRIP_ASSUME_TAC TPROJ_ETA_INVERSION THEN
  EXISTS_TAC `inv(Cx(&2) * E pow 3)` THEN
  ASM_SMT_TAC[TUNNELL_PROJECTION_INVERSION; TPROJ_ETA_QUOTIENT;
    MODULAR_ETA_NONZERO; CSQRT_EQ_0; IN_UPPER_HALFPLANE; IM_DIV_CX; IM_CX]);;

let TUNNELL_PROJECTION_ETA_CUSP = prove
 (`!f j c.
       dweil_automorphic 32 (&3) f /\ j * c = &16
       ==> ?C. !z. z IN upper_halfplane
                   ==> tunnell_projection f
                         (z / (Cx(real_of_int c) * z + Cx(&1))) /
                       modular_eta(z / (Cx(real_of_int c) * z + Cx(&1)))
                       pow 3 =
                       C * vsum (0..63)
                                (\k. dweil_s 32 (tunnell_vector j) (&k) *
                                     f (&k) ((Cx(real_of_int c) * z +
                                              Cx(&1)) /
                                             Cx(real_of_int j))) /
                       modular_eta z pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TPROJ_ETA_CUSP) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `E:complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `inv(Cx(&2) * E pow 3)` THEN
  ASM_SMT_TAC[TUNNELL_PROJECTION_CUSP; TPROJ_ETA_QUOTIENT; MODULAR_ETA_NONZERO;
    CSQRT_EQ_0; TPROJ_CUSP_ARGUMENT; IN_UPPER_HALFPLANE; IM_CX]);;

(* ------------------------------------------------------------------------- *)
(* Translations. eta(z + m)^3 = e(16 m/128) eta(z)^3 for an integer m. If a  *)
(* vector v vanishes outside the classes k with n k^2 = 16 m (mod 128), then *)
(* the sum of the v(k) f_k(w + n) is e(16 m/128) times the sum of the        *)
(* v(k) f_k(w); so its quotient by eta(z + m)^3 is the quotient of the sum   *)
(* at w by eta(z)^3.                                                         *)
(* ------------------------------------------------------------------------- *)

let TPROJ_ETA_CUBE_TRANSLATION = prove
 (`!z m. modular_eta(z + Cx(real_of_int m)) pow 3 =
         cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&16 * m) / &128)) *
         modular_eta z pow 3`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULAR_ETA_ADD_INT; COMPLEX_POW_MUL; GSYM CEXP_N] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_DIV; CX_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;

let TPROJ_QUOTIENT_TRANSLATION = prove
 (`!f (v:int->complex) n m w z.
        dweil_automorphic 32 (&3) f /\ w IN upper_halfplane /\
        (!k. ~(v k = Cx(&0)) ==> (n * k pow 2 == &16 * m) (mod &128))
        ==> vsum (0..63) (\k. v(&k) * f (&k) (w + Cx(real_of_int n))) /
            modular_eta(z + Cx(real_of_int m)) pow 3 =
            vsum (0..63) (\k. v(&k) * f (&k) w) / modular_eta z pow 3`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TPROJ_TRANSLATION; TPROJ_ETA_CUBE_TRANSLATION] THEN
  SUBGOAL_THEN
   `vsum (0..63)
         (\k. (v:int->complex)(&k) *
              cexp(Cx(&2) * Cx pi * ii *
                   Cx(real_of_int(n * &k pow 2) / &128)) *
              (f:int->complex->complex) (&k) w) =
    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&16 * m) / &128)) *
    vsum (0..63) (\k. v(&k) * f (&k) w)`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `(v:int->complex)(&k) = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DWEIL_CEXP_CONG o
      C MATCH_MP (ASSUME `~((v:int->complex)(&k) = Cx(&0))`)) THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(e = Cx(&0)) /\ ~(t = Cx(&0)) ==> (e * y) / (e * t) = y / t`) THEN
    REWRITE_TAC[CEXP_NZ; COMPLEX_POW_EQ_0; MODULAR_ETA_NONZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The squares of the classes in the supports: k^2 = 0 (mod 128) for         *)
(* k = 16 (mod 32), k^2 = 16 for k = 4 (mod 8), and 4 k^2 = 16 for           *)
(* k = 2 (mod 4).                                                            *)
(* ------------------------------------------------------------------------- *)

let TPROJ_SUPPORT_SQUARES = prove
 (`(!k:int. (k == &16) (mod &32)
            ==> (&1 * k pow 2 == &16 * &16) (mod &128)) /\
   (!k:int. (k == &4) (mod &8)
            ==> (&1 * k pow 2 == &16 * &1) (mod &128)) /\
   (!k:int. (k == &2) (mod &4)
            ==> (&4 * k pow 2 == &16 * &1) (mod &128))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THENL
   [EXISTS_TAC `&2 * (&1 + &2 * d) pow 2 - &2:int` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    ALL_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&1 + &2 * d:int` TPROJ_ODD_SQUARE) THEN
  (ANTS_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC]) THEN
  REWRITE_TAC[int_congruent] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:int` THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let TPROJ_SUPPORT_CHARACTERS = prove
 (`(!k. ~(dweil_s 32 (tunnell_vector (&0)) k = Cx(&0))
        ==> (&1 * k pow 2 == &16 * &16) (mod &128)) /\
   (!k. ~(dweil_s 32 (tunnell_vector (&4)) k = Cx(&0))
        ==> (&1 * k pow 2 == &16 * &1) (mod &128)) /\
   (!k. ~(dweil_s 32 (tunnell_vector (-- &4)) k = Cx(&0))
        ==> (&1 * k pow 2 == &16 * &1) (mod &128)) /\
   (!k. ~(dweil_s 32 (tunnell_vector (&2)) k = Cx(&0))
        ==> (&4 * k pow 2 == &16 * &1) (mod &128))`,
  MESON_TAC[TUNNELL_VECTOR_SUPPORT; TPROJ_SUPPORT_SQUARES]);;

(* ------------------------------------------------------------------------- *)
(* The quotient K = F / eta^3. Along the map z |-> z/(c z + 1) with j c = 16 *)
(* and c = n j it has the period 1 if n k^2 = 16 (mod 128) on the support of *)
(* S w_j, and z |-> K(-1/z) has the period 16.                               *)
(* ------------------------------------------------------------------------- *)

let TPROJ_CUSP_PERIOD = prove
 (`!f j c n.
        dweil_automorphic 32 (&3) f /\ j * c = &16 /\ n * j = c /\
        (!k. ~(dweil_s 32 (tunnell_vector j) k = Cx(&0))
             ==> (n * k pow 2 == &16 * &1) (mod &128))
        ==> !z. z IN upper_halfplane
                ==> tunnell_projection f
                      ((z + Cx(&1)) /
                       (Cx(real_of_int c) * (z + Cx(&1)) + Cx(&1))) /
                    modular_eta
                      ((z + Cx(&1)) /
                       (Cx(real_of_int c) * (z + Cx(&1)) + Cx(&1))) pow 3 =
                    tunnell_projection f
                      (z / (Cx(real_of_int c) * z + Cx(&1))) /
                    modular_eta(z / (Cx(real_of_int c) * z + Cx(&1))) pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TUNNELL_PROJECTION_ETA_CUSP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:complex`) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `z + Cx(&1) IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(Cx(real_of_int c) * (z + Cx(&1)) + Cx(&1)) / Cx(real_of_int j) =
    (Cx(real_of_int c) * z + Cx(&1)) / Cx(real_of_int j) +
    Cx(real_of_int n)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `Cx(real_of_int j) * Cx(real_of_int c) = Cx(&16) /\
      Cx(real_of_int n) * Cx(real_of_int j) = Cx(real_of_int c)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM CX_MUL; GSYM int_mul_th; int_of_num_th];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[int_of_num_th] (ISPECL
   [`f:int->complex->complex`; `dweil_s 32 (tunnell_vector j)`; `n:int`;
    `&1:int`; `(Cx(real_of_int c) * z + Cx(&1)) / Cx(real_of_int j)`;
    `z:complex`] TPROJ_QUOTIENT_TRANSLATION)) THEN
  ASM_SMT_TAC[TPROJ_CUSP_ARGUMENT]);;

let TPROJ_INVERSION_PERIOD = prove
 (`!f. dweil_automorphic 32 (&3) f
       ==> !z. z IN upper_halfplane
               ==> tunnell_projection f (--inv(z + Cx(&16))) /
                   modular_eta(--inv(z + Cx(&16))) pow 3 =
                   tunnell_projection f (--inv z) /
                   modular_eta(--inv z) pow 3`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:complex` o
    MATCH_MP TUNNELL_PROJECTION_ETA_INVERSION) THEN
  SUBGOAL_THEN
   `z + Cx(&16) IN upper_halfplane /\ z / Cx(&16) IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_DIV_CX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(z + Cx(&16)) / Cx(&16) = z / Cx(&16) + Cx(&1)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[int_of_num_th] (ISPECL
   [`f:int->complex->complex`; `dweil_s 32 (tunnell_vector (&0))`; `&1:int`;
    `&16:int`; `z / Cx(&16)`; `z:complex`] TPROJ_QUOTIENT_TRANSLATION)) THEN
  ASM_REWRITE_TAC[TPROJ_SUPPORT_CHARACTERS]);;

(* ------------------------------------------------------------------------- *)
(* Hence K = F / eta^3 is invariant under Gamma_0(16), by the criterion      *)
(* GAMMA0_16_INVARIANT: K, K o L, K o L^2 and K o L^-1 have the period 1,    *)
(* and K(z/(16 z + 1)) = K(-1/w) = K(-1/(w + 16)) = K(z) for                 *)
(* w = -1/z - 16.                                                            *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_PROJECTION_ETA_INVARIANT = prove
 (`!f g z.
       dweil_automorphic 32 (&3) f /\
       g IN congruence_subgroup_0 16 /\ z IN upper_halfplane
       ==> tunnell_projection f (fractional_linear g z) /
           modular_eta(fractional_linear g z) pow 3 =
           tunnell_projection f z / modular_eta z pow 3`,
  GEN_TAC THEN ASM_CASES_TAC `dweil_automorphic 32 (&3) f` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
   `\z. tunnell_projection f z / modular_eta z pow 3`
   GAMMA0_16_INVARIANT)) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TUNNELL_PROJECTION_TRANSLATION] THEN
    MP_TAC(SPECL [`z:complex`; `&1:int`] TPROJ_ETA_CUBE_TRANSLATION) THEN
    REWRITE_TAC[int_of_num_th] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[TPROJ_CEXP_VALUES] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(e = Cx(&0)) /\ ~(t = Cx(&0)) ==> (e * y) / (e * t) = y / t`) THEN
    REWRITE_TAC[CEXP_NZ; COMPLEX_POW_EQ_0; MODULAR_ETA_NONZERO];
    MP_TAC(SPECL [`f:int->complex->complex`; `&4:int`; `&4:int`; `&1:int`]
      TPROJ_CUSP_PERIOD);
    MP_TAC(SPECL [`f:int->complex->complex`; `&2:int`; `&8:int`; `&4:int`]
      TPROJ_CUSP_PERIOD);
    MP_TAC(SPECL [`f:int->complex->complex`; `-- &4:int`; `-- &4:int`;
                  `&1:int`] TPROJ_CUSP_PERIOD);
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `--inv z - Cx(&16)` o
      MATCH_MP TPROJ_INVERSION_PERIOD) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP TPROJ_NEG_INV_IN_UPPER_HALFPLANE) THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_SUB; IM_CX; REAL_SUB_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `--inv(--inv z - Cx(&16) + Cx(&16)) = z /\
      --inv(--inv z - Cx(&16)) = z / (Cx(&16) * z + Cx(&1))`
     (fun th -> REWRITE_TAC[th])
    THENL
     [SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(Cx(&16) * z + Cx(&1) = Cx(&0))`
      MP_TAC THENL
       [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_MUL_CX; IM_CX];
        CONV_TAC COMPLEX_FIELD];
      DISCH_THEN(ACCEPT_TAC o SYM)]] THEN
  ASM_REWRITE_TAC[TPROJ_SUPPORT_CHARACTERS] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG; COMPLEX_RING
   `--Cx(&4) * z + Cx(&1) = Cx(&1) - Cx(&4) * z`]);;
