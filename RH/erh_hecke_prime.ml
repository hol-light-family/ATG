(* ========================================================================= *)
(* Degree-one prime sums of Hecke characters, their boundary behaviour on    *)
(* Re s = 1, the residues of their meromorphic continuation to               *)
(* Re s > 1/2, and nonvanishing of Hecke L-functions on the line             *)
(* Re s = 1.                                                                 *)
(*                                                                           *)
(* Main theorems: ERH_HECKE_L_NONVANISHING (nonvanishing on Re s >= 1        *)
(* away from 1), ERH_HECKE_RESIDUE (the residues on Re s >= 1),              *)
(* ERH_HECKE_BOUNDARY (boundary behaviour of the degree-one prime sum),      *)
(* ERH_HECKE_HAS_RESIDUES (the prime series with the local weights           *)
(* continues to Re s > 1/2 with simple poles, residues minus the orders      *)
(* of L).                                                                    *)
(*                                                                           *)
(* Encodings. The weight of a character at a prime p is                      *)
(* erh_hecke_weight k om p (RH/erh_hecke_defs.ml); rh_primes_d_log and       *)
(* rh_primes_has_residues are those of RH/rh_primes_dirichlet.ml (they       *)
(* do not depend on the field); the residues are                             *)
(* Cx(real_of_int(erh_hecke_res k om s)), minus the order of the             *)
(* L-function at s; the boundary behaviour is erh_hecke_boundary_at, in      *)
(* ERH_HECKE_BOUNDARY with the value of erh_hecke_res at 1                   *)
(* (ERH_HECKE_RES_ONE).                                                      *)
(*                                                                           *)
(* Proofs. Internal definitions, prefix erh_hecke_prime_:                    *)
(*  - erh_hecke_prime_x k om P s: the local variable euler(P) N(P)^(-s),     *)
(*    written euler times cexp(--s log N(P));                                *)
(*  - erh_hecke_prime_ld: log N x / (1 - x), the log derivative of the       *)
(*    Euler denominator 1 - x;                                               *)
(*  - erh_hecke_prime_err: log N x^j / (1 - x), j = 2 at the places of       *)
(*    residue degree one and j = 1 otherwise;                                *)
(*    erh_hecke_prime_term: its sum over the places above p;                 *)
(*    erh_hecke_prime_e: the series of the terms over the primes,            *)
(*    holomorphic on Re s > 1/2 (ERH_HECKE_PRIME_E_PROPS);                   *)
(*  - erh_hecke_prime_nld k om s: minus the log derivative of the            *)
(*    L-function with no omitted place; erh_hecke_prime_f = nld - e;         *)
(*    erh_hecke_prime_reg k om z: the regular part of nld at z, a limit.     *)
(* Outline. The series over the primes of the sums of --clog(1 - x) over     *)
(* the places above p is holomorphic on Re s > 1 with the termwise           *)
(* derivative, and its exponential is L (the Euler product grouped by        *)
(* residue primes, FAMILY_PRODUCTS_FIBRES_FINITE), so nld is the series of   *)
(* the ld terms (ERH_HECKE_PRIME_LOGDERIV); removing the error terms         *)
(* leaves the degree-one prime series (ERH_HECKE_PRIME_F_SUM). The normal    *)
(* form of L gives at every point a simple pole of nld with residue res      *)
(* and a holomorphic remainder (ERH_HECKE_PRIME_POLE). The 3-4-1             *)
(* positivity of the degree-one terms (ERH_HECKE_PRIME_LOCAL_NONNEG,         *)
(* ERH_HECKE_PRIME_COMBO) and the limits of r Re F(s + r) at 0               *)
(* (ERH_HECKE_PRIME_LIMIT) give res = 0 on Re s = 1 away from 1              *)
(* (ERH_HECKE_PRIME_EDGE), hence nonvanishing (with ERH_HECKE_L_NONZERO      *)
(* for Re s > 1 and ERH_HECKE_L_EXCISE for S). The boundary function is      *)
(* nld - res(1)/(s - 1) - e, and the continuation of the weighted prime      *)
(* series is series(s) - series(s + 1) with series = reg - e                 *)
(* (ERH_HECKE_HAS_RESIDUES).                                                 *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_dirichlet.ml";;
needs "RH/erh_hecke_theory.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal definitions: local variables, log-derivative and error terms.    *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_prime_x = new_definition
 `erh_hecke_prime_x (k:A ring) om (P:A->bool) (s:complex) =
        erh_hecke_euler k om P *
        cexp(--s * Cx(log(&(ideal_norm (ring_of_integers k) P))))`;;

let erh_hecke_prime_ld = new_definition
 `erh_hecke_prime_ld (k:A ring) om (P:A->bool) (s:complex) =
        Cx(log(&(ideal_norm (ring_of_integers k) P))) *
        erh_hecke_prime_x k om P s / (Cx(&1) - erh_hecke_prime_x k om P s)`;;

let erh_hecke_prime_err = new_definition
 `erh_hecke_prime_err (k:A ring) om (P:A->bool) (s:complex) =
        Cx(log(&(ideal_norm (ring_of_integers k) P))) *
        erh_hecke_prime_x k om P s pow
          (if tr_arith_fin_place_f k P = 1 then 2 else 1) /
        (Cx(&1) - erh_hecke_prime_x k om P s)`;;

let erh_hecke_prime_term = new_definition
 `erh_hecke_prime_term (k:A ring) om (p:num) (s:complex) =
        vsum (tr_arith_p_place k p) (\P. erh_hecke_prime_err k om P s)`;;

let erh_hecke_prime_e = new_definition
 `erh_hecke_prime_e (k:A ring) om (s:complex) =
        infsum {p | prime p} (\p. erh_hecke_prime_term k om p s)`;;

let erh_hecke_prime_nld = new_definition
 `erh_hecke_prime_nld (k:A ring) om (s:complex) =
        --(complex_derivative (erh_hecke_l k om {}) s / erh_hecke_l k om {} s)`;;

let erh_hecke_prime_f = new_definition
 `erh_hecke_prime_f (k:A ring) om (s:complex) =
        erh_hecke_prime_nld k om s - erh_hecke_prime_e k om s`;;

let erh_hecke_prime_reg = new_definition
 `erh_hecke_prime_reg (k:A ring) om (z:complex) =
        lim (at z) (\w. erh_hecke_prime_nld k om w -
                        Cx(real_of_int(erh_hecke_res k om z)) / (w - z))`;;
(* ------------------------------------------------------------------------- *)
(* Norms of finite places and the size of the local variables.               *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_PRIME_NORM_FACTS = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> prime(tr_arith_fin_place_res_prime k P) /\
            2 <= tr_arith_fin_place_res_prime k P /\
            tr_arith_fin_place_res_prime k P <=
            ideal_norm (ring_of_integers k) P /\
            2 <= ideal_norm (ring_of_integers k) P /\
            (tr_arith_fin_place_f k P = 1
             ==> ideal_norm (ring_of_integers k) P =
                 tr_arith_fin_place_res_prime k P) /\
            (~(tr_arith_fin_place_f k P = 1)
             ==> tr_arith_fin_place_res_prime k P EXP 2 <=
                 ideal_norm (ring_of_integers k) P)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABS_NORM_EQ; TR_ARITH_FIN_PLACE_RES_PRIME;
    TR_ARITH_FIN_PLACE_F_POS; PRIME_GE_2; LE_TRANS; EXP_1; LE_EXP]);;

let ERH_HECKE_PRIME_DEN_EQ = prove
 (`!(k:A ring) om P s.
        number_field k /\ P IN tr_arith_fin_place k
        ==> erh_hecke_euler_den k om P s = Cx(&1) - erh_hecke_prime_x k om P s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_euler_den; erh_hecke_prime_x] THEN
  SUBGOAL_THEN `2 <= ideal_norm (ring_of_integers k) (P:A->bool)` MP_TAC THENL
   [ASM_SIMP_TAC[ERH_HECKE_IDEAL_NORM_GE_2]; ALL_TAC] THEN
  SPEC_TAC(`ideal_norm (ring_of_integers k) (P:A->bool)`,`N:num`) THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG; GSYM CEXP_NEG] THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let ERH_HECKE_PRIME_X_NORM = prove
 (`!(k:A ring) om P s.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k
        ==> norm(erh_hecke_prime_x k om P s) <=
            exp(--(Re s) * log(&(ideal_norm (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[erh_hecke_prime_x; COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_NEG] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; ERH_HECKE_EULER_NORM_LE]);;

let ERH_HECKE_PRIME_X_DERIV = prove
 (`!(k:A ring) om P z.
        ((\s. erh_hecke_prime_x k om P s) has_complex_derivative
         (--Cx(log(&(ideal_norm (ring_of_integers k) P))) *
          erh_hecke_prime_x k om P z)) (at z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_hecke_prime_x] THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING);;
let ERH_HECKE_PRIME_X_BOUND = prove
 (`!(k:A ring) om P s (sg:real).
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ &0 <= sg /\ sg <= Re s
        ==> norm(erh_hecke_prime_x k om P s) <=
            exp(--sg * log(&(tr_arith_fin_place_res_prime k P)))`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `exp(--(Re s) * log(&(ideal_norm (ring_of_integers
    k) (P:A->bool))))` THEN
  ASM_SIMP_TAC[ERH_HECKE_PRIME_X_NORM; REAL_EXP_MONO_LE] THEN
  MP_TAC(SPEC_ALL ERH_HECKE_PRIME_NORM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ideal_norm (ring_of_integers k) (P:A->bool)`,`N:num`) THEN
  SPEC_TAC(`tr_arith_fin_place_res_prime k (P:A->bool)`,`q:num`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= log(&(q:num)) /\ log(&q) <= log(&(N:num))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC LOG_POS; MATCH_MP_TAC LOG_MONO_LE_IMP] THEN
    REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LNEG; REAL_LE_NEG2] THEN
  TRANS_TAC REAL_LE_TRANS `(sg:real) * log(&(N:num))` THEN
  ASM_SMT_TAC[REAL_LE_RMUL]);;

let ERH_HECKE_PRIME_EXP_LOG_LE = prove
 (`!(q:num) (sg:real). 2 <= q /\ &0 <= sg
             ==> exp(--sg * log(&q)) <= exp(--sg * log(&2))`,
  ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_MUL_LNEG; REAL_LE_NEG2; REAL_LE_LMUL; LOG_MONO_LE_IMP]);;

let ERH_HECKE_PRIME_EXP_HALF = prove
 (`exp(--(&1 / &2) * log(&2)) <= &3 / &4`,
  ABBREV_TAC `u = exp(--(&1 / &2) * log(&2:real))` THEN
  SUBGOAL_THEN `&0 < u /\ u * u = inv(&2:real)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN SIMP_TAC[REAL_EXP_POS_LT; GSYM REAL_EXP_ADD;
      REAL_ARITH `--(&1 / &2) * l + --(&1 / &2) * l = --l`; REAL_EXP_NEG; EXP_LOG; REAL_OF_NUM_LT;
      ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&3 / &4) * (&3 / &4) < (u:real) * u` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV]);;

let ERH_HECKE_PRIME_EXP_ONE = prove
 (`exp(--(&1) * log(&2)) = &1 / &2:real`,
  SIMP_TAC[REAL_MUL_LNEG; REAL_MUL_LID; REAL_EXP_NEG; EXP_LOG; REAL_OF_NUM_LT; ARITH] THEN
  REAL_ARITH_TAC);;

let ERH_HECKE_PRIME_X_HALF = prove
 (`!(k:A ring) om P s.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ &1 / &2 <= Re s
        ==> norm(erh_hecke_prime_x k om P s) <= &3 / &4`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `exp(--(&1 / &2) *
    log(&(tr_arith_fin_place_res_prime k (P:A->bool))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_PRIME_X_BOUND];
    ASM_SMT_TAC[ERH_HECKE_PRIME_EXP_HALF; ERH_HECKE_PRIME_EXP_LOG_LE;
      ERH_HECKE_PRIME_NORM_FACTS]]);;

let ERH_HECKE_PRIME_X_ONE = prove
 (`!(k:A ring) om P s.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ &1 <= Re s
        ==> norm(erh_hecke_prime_x k om P s) <= &1 / &2`,
  ASM_SMT_TAC[ERH_HECKE_PRIME_X_BOUND; ERH_HECKE_PRIME_EXP_ONE; ERH_HECKE_PRIME_EXP_LOG_LE;
    ERH_HECKE_PRIME_NORM_FACTS]);;

let ERH_HECKE_PRIME_CLOG_BOUND = prove
 (`!z. norm z <= &1 / &2 ==> norm(clog(Cx(&1) - z)) <= &2 * norm z`,
  MATCH_ACCEPT_TAC NORM_CLOG_BOUND);;
(* ------------------------------------------------------------------------- *)
(* The logarithm of the Euler product and its derivative (Re s > 1).         *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_PRIME_LOG_TERM_DERIV = prove
 (`!(k:A ring) om P x.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ &1 <= Re x
        ==> ((\s. --clog(Cx(&1) - erh_hecke_prime_x k om P s))
             has_complex_derivative --(erh_hecke_prime_ld k om P x)) (at x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(erh_hecke_prime_x (k:A ring) om (P:A->bool) x) <= &1 / &2` MP_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_PRIME_X_ONE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[erh_hecke_prime_ld; erh_hecke_prime_x] THEN
  SPEC_TAC(`log(&(ideal_norm (ring_of_integers k) (P:A->bool)))`,`l:real`) THEN
  SPEC_TAC(`erh_hecke_euler k om (P:A->bool)`,`e:complex`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Re(Cx(&1) - e * cexp(--x * Cx l))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RE_SUB; RE_CX; COMPLEX_NORM_GE_RE_IM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&1) - e * cexp(--x * Cx l) = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN ASM_SIMP_TAC[RE_CX; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  COMPLEX_DIFF_TAC THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `~(Cx(&1) - e * cexp(--x * Cx l) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let ERH_HECKE_PRIME_LOG_TERM_BOUND = prove
 (`!(k:A ring) om P y b.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ &1 <= b /\ b <= Re y
        ==> norm(clog(Cx(&1) - erh_hecke_prime_x k om P y)) <=
            &2 * exp(--b * log(&(tr_arith_fin_place_res_prime k P)))`,
  ASM_SMT_TAC[REAL_LE_TRANS; ERH_HECKE_PRIME_CLOG_BOUND; ERH_HECKE_PRIME_X_ONE; REAL_LE_LMUL;
    ERH_HECKE_PRIME_X_BOUND]);;

let ERH_HECKE_PRIME_SUMMABLE_PRIMES = prove
 (`!c b. &0 <= c /\ &1 < b
         ==> summable {p | prime p} (\n. Cx(c * exp(--b * log(&n))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMMABLE_SUBSET_COMPLEX THEN
  EXISTS_TAC `from 1` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_CX; RE_CX; REAL_LE_MUL; REAL_EXP_POS_LE];
    SUBGOAL_THEN `real_summable (from 1) (\n. c * exp(--b * log(&n)))`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
      MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
      EXISTS_TAC `\n. inv(&n rpow b)` THEN
      ASM_SMT_TAC[REAL_SUMMABLE_ZETA; IN_FROM; rpow; REAL_EXP_NEG];
      REWRITE_TAC[REAL_SUMMABLE_COMPLEX; o_DEF]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_FROM] THEN
    MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`]]);;
let ERH_HECKE_PRIME_CEXP_LOG = prove
 (`!(k:A ring) om P x.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ &1 <= Re x
        ==> cexp(--clog(Cx(&1) - erh_hecke_prime_x k om P x)) =
            inv(erh_hecke_euler_den k om P x)`,
  ASM_SMT_TAC[ERH_HECKE_PRIME_X_ONE; ERH_HECKE_PRIME_DEN_EQ; CEXP_NEG; CEXP_CLOG; COMPLEX_SUB_0;
    COMPLEX_NORM_CX]);;

let ERH_HECKE_PRIME_EULER_LIM = prove
 (`!(k:A ring) om x.
        number_field k /\ finite_order_hecke_character k om /\ &1 < Re x
        ==> ((\n. cexp(vsum ({p | prime p} INTER (0..n))
                    (\p. vsum (tr_arith_p_place k p)
                          (\P. --clog(Cx(&1) - erh_hecke_prime_x k om P x)))))
             --> erh_hecke_l k om {} x) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_arith_fin_place_res_prime (k:A ring)`;
                 `tr_arith_fin_place (k:A ring)`; `{p | prime p}`;
                 `\P. inv(erh_hecke_euler_den (k:A ring) om P x)`;
                 `erh_hecke_l (k:A ring) om {} x`]
    FAMILY_PRODUCTS_FIBRES_FINITE) THEN
  ASM_SIMP_TAC[GSYM tr_arith_p_place; IN_ELIM_THM; TR_ARITH_FIN_PLACE_RES_PRIME;
    TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; ERH_HECKE_L_EMPTY_EULER_PRODUCT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`{p | prime p}`;
                 `\y. cproduct (tr_arith_p_place (k:A ring) y)
                        (\P. inv(erh_hecke_euler_den k om P x))`;
                 `erh_hecke_l (k:A ring) om {} x`;
                 `\n. {p | prime p} INTER (0..n)`]
    FAMILY_PRODUCTS_SEQUENTIALLY) THEN
  ASM_REWRITE_TAC[FINITE_INTER_NUMSEG; INTER_SUBSET] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[SUBSET; IN_INTER; IN_NUMSEG] THEN
      MESON_TAC[ARITH_RULE `x <= n ==> x <= n + 1`];
      ASM_SMT_TAC[IN_NUMSEG]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[CEXP_VSUM; FINITE_INTER_NUMSEG; CPRODUCT_EQ; TR_ARITH_FIN_PLACE_FINITE_RES_PRIME;
    TR_ARITH_MEM_P_PLACES; ERH_HECKE_PRIME_CEXP_LOG]);;
let ERH_HECKE_PRIME_LOGDERIV = prove
 (`!(k:A ring) om.
        number_field k /\ finite_order_hecke_character k om
        ==> !s. &1 < Re s
                ==> ~(erh_hecke_l k om {} s = Cx(&0)) /\
                    ((\p. vsum (tr_arith_p_place k p)
                             (\P. erh_hecke_prime_ld k om P s))
                     sums erh_hecke_prime_nld k om s) {p | prime p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p s. vsum (tr_arith_p_place (k:A ring) p)
             (\P. --clog(Cx(&1) - erh_hecke_prime_x k om P s))`;
    `\p s. vsum (tr_arith_p_place (k:A ring) p)
             (\P. --(erh_hecke_prime_ld k om P s))`;
    `{s:complex | &1 < Re s}`; `{p | prime p}`]
   SERIES_AND_DERIVATIVE_COMPARISON_COMPLEX) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_RE_GT];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN
      ASM_SMT_TAC[TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; TR_ARITH_MEM_P_PLACES;
        ERH_HECKE_PRIME_LOG_TERM_DERIV];
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      EXISTS_TAC `(Re x - &1) / &2` THEN
      EXISTS_TAC `\n. Cx((&2 * &(extension_degree (subfield_generated (k:A ring) {},k) I)) *
                         exp(--((Re x + &1) / &2) * log(&n)))` THEN
      EXISTS_TAC `0` THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        ASM_SMT_TAC[ERH_HECKE_PRIME_SUMMABLE_PRIMES];
        ASM_SMT_TAC[REAL_CX; RE_CX; REAL_LE_MUL; REAL_EXP_POS_LE];
        REPEAT GEN_TAC THEN
        REWRITE_TAC[IN_BALL; LE_0] THEN STRIP_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_CX] THEN TRANS_TAC REAL_LE_TRANS `sum (tr_arith_p_place (k:A ring)
          n) (\P. &2 * exp(--((Re x + &1) / &2) * log(&n)))` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[REAL_LE_TRANS; VSUM_NORM; TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; SUM_LE;
            TR_ARITH_MEM_P_PLACES; NORM_NEG; ERH_HECKE_PRIME_LOG_TERM_BOUND; COMPLEX_NORM_GE_RE_IM;
            dist; RE_SUB];
          ASM_SIMP_TAC[SUM_CONST; TR_ARITH_FIN_PLACE_FINITE_RES_PRIME] THEN
          TRANS_TAC REAL_LE_TRANS `&(extension_degree (subfield_generated (k:A ring) {},k) I) * (&2
            * exp(--((Re x + &1) / &2) * log(&n)))` THEN
          ASM_SMT_TAC[REAL_LE_RMUL; TR_ARITH_CARD_P_PLACES_LE; REAL_EXP_POS_LE]]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` (LABEL_TAC "g"))) THEN
  SUBGOAL_THEN `!w. &1 < Re w ==> erh_hecke_l (k:A ring) om {} w = cexp(g w)`
  (LABEL_TAC "L") THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    ASM_SMT_TAC[ERH_HECKE_PRIME_EULER_LIM; TRIVIAL_LIMIT_SEQUENTIALLY; LIM_CONTINUOUS_FUNCTION;
      CONTINUOUS_AT_CEXP; sums];
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  REMOVE_THEN "g" (MP_TAC o SPEC `s:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(erh_hecke_l (k:A ring) om {} has_complex_derivative
                 (cexp(g s) * g' s)) (at s)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC [`\w. cexp((g:complex->complex) w)`;
                          `{w:complex | &1 < Re w}`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_RE_GT];
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[IN_ELIM_THM];
      SUBGOAL_THEN `((cexp o (g:complex->complex)) has_complex_derivative
                     (cexp(g s) * g' s)) (at s)` MP_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_DIFF_CHAIN_AT; HAS_COMPLEX_DERIVATIVE_CEXP];
        REWRITE_TAC[o_DEF]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CEXP_NZ] THEN REWRITE_TAC[erh_hecke_prime_nld] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
  ASM_SIMP_TAC[CEXP_NZ; COMPLEX_FIELD
   `~(a = Cx(&0)) ==> --((a * b) / a) = --b`] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SERIES_NEG o
    check (fun th -> can (find_term ((=) `g':complex->complex`)) (concl th) &&
                     not (is_imp (concl th)) &&
                     not (can (find_term ((=) `has_complex_derivative`)) (concl th)))) THEN
  REWRITE_TAC[VSUM_NEG; COMPLEX_NEG_NEG]);;
(* ------------------------------------------------------------------------- *)
(* The error terms: bounds and holomorphy on Re s > 1/2.                     *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_PRIME_LOG_LE_EXP = prove
 (`!x e. &0 < x /\ &0 < e ==> log x <= exp(e * log x) / e`,
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_EXP_LE_X]);;

let ERH_HECKE_PRIME_ERR_EXPONENT = prove
 (`!q f e r. 2 <= q /\ 1 <= f /\ &0 < e /\ &1 / &2 + &2 * e <= r
             ==> (e - &(if f = 1 then 2 else 1) * r) * log(&(q EXP f)) <=
                 --(&1 + &2 * e) * log(&q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log(&q)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_POW; LOG_POW; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&2 <= &f` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (f - &2) * (r - e) /\ &1 + &2 * e <= &2 * (r - e)
                             ==> (e - &1 * r) * f <= --(&1 + &2 * e)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let ERH_HECKE_PRIME_X_HOLO = prove
 (`!(k:A ring) om P s. erh_hecke_prime_x k om P holomorphic_on s`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[holomorphic_on; ETA_AX; ERH_HECKE_PRIME_X_DERIV;
    HAS_COMPLEX_DERIVATIVE_AT_WITHIN]);;

let ERH_HECKE_PRIME_ERR_HOLO = prove
 (`!(k:A ring) om P.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k
        ==> (\s. erh_hecke_prime_err k om P s) holomorphic_on
            {s | &1 / &2 < Re s}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_prime_err] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_POW; ETA_AX; ERH_HECKE_PRIME_X_HOLO];
    ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; ETA_AX; ERH_HECKE_PRIME_X_HOLO];
    ASM_SMT_TAC[ERH_HECKE_PRIME_X_HALF; COMPLEX_SUB_0; COMPLEX_NORM_CX]]);;
let ERH_HECKE_PRIME_ERR_BOUND = prove
 (`!(k:A ring) om P y e.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ &0 < e /\ &1 / &2 + &2 * e <= Re y
        ==> norm(erh_hecke_prime_err k om P y) <=
            &4 / e * exp(--(&1 + &2 * e) *
                         log(&(tr_arith_fin_place_res_prime k P)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(erh_hecke_prime_x (k:A ring) om (P:A->bool) y) <= &3 / &4`
  MP_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_PRIME_X_HALF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `om:adele->complex`;
                 `P:A->bool`; `y:complex`] ERH_HECKE_PRIME_X_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL ERH_HECKE_PRIME_NORM_FACTS) THEN
  MP_TAC(GSYM(SPEC_ALL TR_ARITH_FIN_PLACE_ABS_NORM_EQ)) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_F_POS) THEN
  ASM_REWRITE_TAC[erh_hecke_prime_err; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV;
                  COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
  SPEC_TAC(`erh_hecke_prime_x (k:A ring) om (P:A->bool) y`,`z:complex`) THEN
  SPEC_TAC(`ideal_norm (ring_of_integers k) (P:A->bool)`,`N:num`) THEN
  SPEC_TAC(`tr_arith_fin_place_f k (P:A->bool)`,`f:num`) THEN
  SPEC_TAC(`tr_arith_fin_place_res_prime k (P:A->bool)`,`q:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= log(&N)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &4 <= norm(Cx(&1) - z)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_TRIANGLE_SUB; COMPLEX_NORM_CX];
    ALL_TAC] THEN
  ABBREV_TAC `j = if f = 1 then 2 else 1` THEN
  TRANS_TAC REAL_LE_TRANS `log(&N) * (&4 * exp(&j * (--(Re y) * log(&N))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < norm(Cx(&1) - z)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `exp(&j * (--(Re y) * log(&N)))` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_EXP_N; REAL_POW_LE2; NORM_POS_LE];
      MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &1 / &4 <= n /\ &0 <= x * (&4 * n - &1)
                               ==> x <= (&4 * x) * n`) THEN
      ASM_SMT_TAC[REAL_EXP_POS_LE; REAL_LE_MUL]];
    TRANS_TAC REAL_LE_TRANS `(exp(e * log(&N)) / e) * (&4 * exp(&j * (--(Re y) * log(&N))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; ERH_HECKE_PRIME_LOG_LE_EXP; REAL_EXP_POS_LE];
      SUBGOAL_THEN
       `(exp(e * log(&N)) / e) * (&4 * exp(&j * (--(Re y) * log(&N)))) =
        &4 / e * exp((e - &j * Re y) * log(&N))`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_RING `(e - j * r) * l:real = e * l + j * (--r * l)`;
                    REAL_EXP_ADD; real_div] THEN
        CONV_TAC REAL_RING;
        ALL_TAC] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_DIV; REAL_EXP_MONO_LE; ERH_HECKE_PRIME_ERR_EXPONENT]]]);;
let ERH_HECKE_PRIME_TERM_BOUND = prove
 (`!(k:A ring) om p y e.
        number_field k /\ finite_order_hecke_character k om /\ prime p /\
        &0 < e /\ &1 / &2 + &2 * e <= Re y
        ==> norm(erh_hecke_prime_term k om p y) <=
            (&(extension_degree (subfield_generated k {},k) I) * &4 / e) *
            exp(--(&1 + &2 * e) * log(&p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_prime_term] THEN
  TRANS_TAC REAL_LE_TRANS `sum (tr_arith_p_place (k:A ring) p) (\P. &4 / e * exp(--(&1 + &2 * e) *
    log(&p)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_NORM_LE; TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; TR_ARITH_MEM_P_PLACES;
     ERH_HECKE_PRIME_ERR_BOUND];
    ASM_SIMP_TAC[SUM_CONST; TR_ARITH_FIN_PLACE_FINITE_RES_PRIME] THEN
    TRANS_TAC REAL_LE_TRANS `&(extension_degree (subfield_generated (k:A ring) {},k) I) * (&4 / e *
      exp(--(&1 + &2 * e) * log(&p)))` THEN
    ASM_SMT_TAC[REAL_LE_RMUL; TR_ARITH_CARD_P_PLACES_LE; REAL_LE_MUL;
      REAL_EXP_POS_LE; REAL_LE_DIV]]);;

let ERH_HECKE_PRIME_E_PROPS = prove
 (`!(k:A ring) om.
        number_field k /\ finite_order_hecke_character k om
        ==> erh_hecke_prime_e k om holomorphic_on {s | &1 / &2 < Re s} /\
            (!s. &1 / &2 < Re s
                 ==> ((\p. erh_hecke_prime_term k om p s) sums
                      erh_hecke_prime_e k om s) {p | prime p})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\p s. erh_hecke_prime_term (k:A ring) om p s`;
                 `{s:complex | &1 / &2 < Re s}`; `{p | prime p}`]
    SERIES_DIFFERENTIABLE_COMPARISON_COMPLEX) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_RE_GT];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `{s:complex | &1 / &2 < Re s}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; GSYM real_gt; OPEN_HALFSPACE_RE_GT] THEN
      ASM_SIMP_TAC[real_gt; erh_hecke_prime_term; HOLOMORPHIC_ON_VSUM;
        TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; TR_ARITH_MEM_P_PLACES; ERH_HECKE_PRIME_ERR_HOLO];
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      EXISTS_TAC `(Re x - &1 / &2) / &4` THEN
      EXISTS_TAC
       `\n. Cx((&(extension_degree (subfield_generated (k:A ring) {},k) I) *
                &4 / ((Re x - &1 / &2) / &4)) *
               exp(--(&1 + &2 * ((Re x - &1 / &2) / &4)) * log(&n)))` THEN
      EXISTS_TAC `0` THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC ERH_HECKE_PRIME_SUMMABLE_PRIMES THEN ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV];
        ASM_SMT_TAC[REAL_CX; RE_CX; REAL_LE_MUL; REAL_EXP_POS_LE; REAL_LE_DIV];
        REPEAT GEN_TAC THEN
        REWRITE_TAC[IN_BALL; LE_0] THEN STRIP_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_CX] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= abs y`) THEN
        ASM_SMT_TAC[ERH_HECKE_PRIME_TERM_BOUND; COMPLEX_NORM_GE_RE_IM; dist; RE_SUB]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:complex->complex`) THEN
  SUBGOAL_THEN `!s. &1 / &2 < Re s ==> erh_hecke_prime_e (k:A ring) om s = g s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_hecke_prime_e; INFSUM_UNIQUE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN EXISTS_TAC `g:complex->complex` THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; GSYM real_gt; OPEN_HALFSPACE_RE_GT;
             GSYM complex_differentiable] THEN
    REWRITE_TAC[real_gt; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The degree-one prime series.                                              *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_PRIME_LD_SUB_ERR = prove
 (`!(k:A ring) om P s.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ &1 <= Re s
        ==> erh_hecke_prime_ld k om P s - erh_hecke_prime_err k om P s =
            if tr_arith_fin_place_f k P = 1
            then Cx(log(&(ideal_norm (ring_of_integers k) P))) *
                 erh_hecke_prime_x k om P s
            else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(erh_hecke_prime_x (k:A ring) om (P:A->bool) s) <= &1 / &2`
  MP_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_PRIME_X_ONE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[erh_hecke_prime_ld; erh_hecke_prime_err] THEN
  SPEC_TAC(`erh_hecke_prime_x (k:A ring) om (P:A->bool) s`,`z:complex`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(Cx(&1) - z = Cx(&0))` MP_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SUB_0; COMPLEX_NORM_CX];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_POW_1; COMPLEX_SUB_REFL] THEN
  SPEC_TAC(`Cx(log(&(ideal_norm (ring_of_integers k) (P:A->bool))))`,`c:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let ERH_HECKE_PRIME_MAIN_SUM = prove
 (`!(k:A ring) om p s.
        number_field k
        ==> vsum (tr_arith_p_place k p)
              (\P. if tr_arith_fin_place_f k P = 1
                   then Cx(log(&(ideal_norm (ring_of_integers k) P))) *
                        erh_hecke_prime_x k om P s
                   else Cx(&0)) =
            erh_hecke_weight k om p * Cx(log(&p)) * cexp(--s * Cx(log(&p)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET; GSYM erh_hecke_ones;
    erh_hecke_weight] THEN
  ASM_SMT_TAC[VSUM_COMPLEX_RMUL; ERH_HECKE_ONES_FINITE; VSUM_EQ; erh_hecke_prime_x;
    ERH_HECKE_IDEAL_NORM_ONES; COMPLEX_MUL_AC]);;
let ERH_HECKE_PRIME_F_SUM = prove
 (`!(k:A ring) om s.
        number_field k /\ finite_order_hecke_character k om /\ &1 < Re s
        ==> ((\p. erh_hecke_weight k om p * Cx(log(&p)) *
                  cexp(--s * Cx(log(&p))))
             sums erh_hecke_prime_f k om s) {p | prime p}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_prime_f] THEN
  MP_TAC(ISPECL
   [`\p. vsum (tr_arith_p_place (k:A ring) p) (\P. erh_hecke_prime_ld k om P s)`;
    `erh_hecke_prime_nld (k:A ring) om s`;
    `\p. erh_hecke_prime_term (k:A ring) om p s`;
    `erh_hecke_prime_e (k:A ring) om s`;
    `{p | prime p}`] SERIES_SUB) THEN
  ASM_SMT_TAC[SUMS_EQ; erh_hecke_prime_term; VSUM_SUB;
    TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; VSUM_EQ; TR_ARITH_MEM_P_PLACES; ERH_HECKE_PRIME_LD_SUB_ERR;
    ERH_HECKE_PRIME_MAIN_SUM; ERH_HECKE_PRIME_LOGDERIV; ERH_HECKE_PRIME_E_PROPS]);;
(* ------------------------------------------------------------------------- *)
(* Simple poles of the log derivative and its regular part.                  *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_PRIME_POLE = prove
 (`!(k:A ring) om z.
        number_field k /\ finite_order_hecke_character k om
        ==> ?h r. &0 < r /\ h holomorphic_on ball(z,r) /\
                  !w. w IN ball(z,r) /\ ~(w = z)
                      ==> erh_hecke_l k om {} analytic_on {w} /\
                          ~(erh_hecke_l k om {} w = Cx(&0)) /\
                          erh_hecke_prime_nld k om w =
                          Cx(real_of_int(erh_hecke_res k om z)) / (w - z) +
                          h w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `erh_hecke_mero_nf (erh_hecke_l (k:A ring) om {}) z /\
    ~(eventually (\w. erh_hecke_l (k:A ring) om {} w = Cx(&0)) (at z)) /\
    (!w. ~(w = Cx(&1)) ==> erh_hecke_l (k:A ring) om {} analytic_on {w})`
  MP_TAC THENL
   [ASM_SIMP_TAC[ERH_HECKE_L_MERO_NF; ERH_HECKE_L_NOT_EVENTUALLY_ZERO;
                 ERH_HECKE_L_ANALYTIC_OFF_ONE; FINITE_EMPTY; EMPTY_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[erh_hecke_res; erh_hecke_prime_nld] THEN
  SPEC_TAC(`erh_hecke_l (k:A ring) om {}`,`L:complex->complex`) THEN
  GEN_TAC THEN REWRITE_TAC[erh_hecke_mero_nf] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `n:int` (X_CHOOSE_THEN `h0:complex->complex`
     (X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC)))) THENL
   [ASM_SMT_TAC[EVENTUALLY_AT; IN_BALL; DIST_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `erh_hecke_mero_order L z = n` SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_MERO_ORDER_UNIQUE THEN
    ASM_SMT_TAC[EVENTUALLY_AT; IN_BALL; DIST_SYM];
    ALL_TAC] THEN
  UNDISCH_TAC `(h0:complex->complex) analytic_on {z}` THEN
  GEN_REWRITE_TAC LAND_CONV [analytic_on] THEN
  REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(h0:complex->complex) continuous (at z)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT;
      OPEN_BALL; CENTRE_IN_BALL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h0:complex->complex`; `z:complex`; `Cx(&0)`]
    CONTINUOUS_AT_AVOID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `r3 = if z = Cx(&1) then &1 else dist(z,Cx(&1))` THEN
  SUBGOAL_THEN `&0 < r3 /\ !w. dist(z,w) < r3 /\ ~(w = z) ==> ~(w = Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIST_POS_LT];
    ALL_TAC] THEN
  EXISTS_TAC `\w. --(complex_derivative h0 w / (h0:complex->complex) w)` THEN
  EXISTS_TAC `min r0 (min r1 (min r2 r3))` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `ball(z:complex,r1)` THEN
      ASM_SMT_TAC[ETA_AX; HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_BALL; IN_BALL];
      ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; IN_BALL];
      ASM_SMT_TAC[IN_BALL]];
    ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(w - z = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h0:complex->complex) w = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(complex_zpow (w - z) n = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_ZPOW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((L:complex->complex) has_complex_derivative
     (complex_zpow (w - z) n * complex_derivative h0 w +
      (Cx(real_of_int n) * complex_zpow (w - z) (n - &1) * Cx(&1)) * h0 w))
    (at w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\u. complex_zpow (u - z) n * (h0:complex->complex) u`;
      `ball(z:complex,min r0 r1)`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[OPEN_BALL];
      ASM_REWRITE_TAC[IN_BALL; REAL_LT_MIN];
      ASM_SMT_TAC[IN_BALL];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\u:complex. u - z`; `Cx(&1)`; `w:complex`; `n:int`]
          HAS_COMPLEX_DERIVATIVE_COMPLEX_ZPOW_AT) THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
        COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
        ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT;
          OPEN_BALL; IN_BALL]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[COMPLEX_ENTIRE; IN_BALL];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    ASM_SIMP_TAC[COMPLEX_ZPOW_SUB; COMPLEX_ZPOW_1; IN_BALL; int_neg_th; CX_NEG] THEN
    UNDISCH_TAC `~(complex_zpow (w - z) n = Cx(&0))` THEN
    UNDISCH_TAC `~((h0:complex->complex) w = Cx(&0))` THEN
    UNDISCH_TAC `~(w - z = Cx(&0))` THEN
    SPEC_TAC(`complex_derivative h0 w`,`d:complex`) THEN
    SPEC_TAC(`Cx(real_of_int n)`,`c:complex`) THEN
    SPEC_TAC(`complex_zpow (w - z) n`,`a:complex`) THEN
    SPEC_TAC(`(h0:complex->complex) w`,`b:complex`) THEN
    SPEC_TAC(`w - z:complex`,`t:complex`) THEN
    REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD]);;
let ERH_HECKE_PRIME_DIV_ZERO = prove
 (`(!x. Cx(&0) / x = Cx(&0)) /\ (!x. x / Cx(&0) = Cx(&0))`,
  REWRITE_TAC[complex_div; COMPLEX_INV_0; COMPLEX_MUL_LZERO;
              COMPLEX_MUL_RZERO]);;

let ERH_HECKE_PRIME_NLD_ANALYTIC = prove
 (`!(k:A ring) om w.
        erh_hecke_l k om {} analytic_on {w} /\
        ~(erh_hecke_l k om {} w = Cx(&0))
        ==> erh_hecke_prime_nld k om analytic_on {w}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `erh_hecke_prime_nld (k:A ring) om =
    (\s. --(complex_derivative (erh_hecke_l k om {}) s / erh_hecke_l k om {} s))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; erh_hecke_prime_nld]; ALL_TAC] THEN
  SPEC_TAC(`erh_hecke_l (k:A ring) om {}`,`L:complex->complex`) THEN
  GEN_TAC THEN REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  SUBGOAL_THEN `(L:complex->complex) continuous (at w)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT;
      OPEN_BALL; CENTRE_IN_BALL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:complex->complex`; `w:complex`; `Cx(&0)`]
    CONTINUOUS_AT_AVOID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min e e2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; ETA_AX; HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_BALL; IN_BALL]);;

let ERH_HECKE_PRIME_REG_EQ = prove
 (`!(k:A ring) om w.
        erh_hecke_l k om {} analytic_on {w} /\
        ~(erh_hecke_l k om {} w = Cx(&0))
        ==> erh_hecke_res k om w = &0 /\
            erh_hecke_prime_reg k om w = erh_hecke_prime_nld k om w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `erh_hecke_res (k:A ring) om w = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_hecke_res; ERH_HECKE_MERO_ORDER_ANALYTIC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[erh_hecke_prime_reg; int_of_num_th; ERH_HECKE_PRIME_DIV_ZERO;
                  COMPLEX_SUB_RZERO; ETA_AX] THEN
  ASM_SMT_TAC[TENDSTO_LIM; TRIVIAL_LIMIT_AT; CONTINUOUS_AT;
    COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT; ANALYTIC_ON_IMP_DIFFERENTIABLE_AT;
    ERH_HECKE_PRIME_NLD_ANALYTIC]);;

let ERH_HECKE_PRIME_REG_ANALYTIC = prove
 (`!(k:A ring) om z.
        number_field k /\ finite_order_hecke_character k om
        ==> (\w. erh_hecke_prime_reg k om w -
                 Cx(real_of_int(erh_hecke_res k om z)) / (w - z))
            analytic_on {z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_HECKE_PRIME_POLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex`
   (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN EXISTS_TAC `h:complex->complex` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `w:complex = z` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_REFL; ERH_HECKE_PRIME_DIV_ZERO; COMPLEX_SUB_RZERO;
      erh_hecke_prime_reg] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TENDSTO_LIM THEN REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`h:complex->complex`; `r:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u:complex`) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[IN_BALL; DIST_SYM; DIST_NZ];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
      ASM_SMT_TAC[CONTINUOUS_AT; COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT;
        HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_BALL]];
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ERH_HECKE_PRIME_REG_EQ] THEN
    CONV_TAC COMPLEX_RING]);;
(* ------------------------------------------------------------------------- *)
(* Behaviour near the line Re s = 1.                                         *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_PRIME_LIMIT = prove
 (`!(k:A ring) om s e.
        number_field k /\ finite_order_hecke_character k om /\
        &1 <= Re s /\ &0 < e
        ==> ?d. &0 < d /\
                !r. &0 < r /\ r < d
                    ==> abs(r * Re(erh_hecke_prime_f k om (s + Cx r)) -
                            real_of_int(erh_hecke_res k om s)) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `om:adele->complex`; `s:complex`] ERH_HECKE_PRIME_POLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex`
   (X_CHOOSE_THEN `r0:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pole"))))) THEN
  SUBGOAL_THEN
   `(\w. (h:complex->complex) w - erh_hecke_prime_e (k:A ring) om w)
    continuous (at s)`
  MP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_SUB THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    REWRITE_TAC[] THENL
     [EXISTS_TAC `ball(s:complex,r0)` THEN
      ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL];
      EXISTS_TAC `{s:complex | &1 / &2 < Re s}` THEN
      ASM_SIMP_TAC[ERH_HECKE_PRIME_E_PROPS; IN_ELIM_THM; GSYM real_gt; OPEN_HALFSPACE_RE_GT] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `&1`) THEN
  REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "cont"))) THEN
  ABBREV_TAC
   `B = norm((h:complex->complex) s - erh_hecke_prime_e (k:A ring) om s) + &1` THEN
  SUBGOAL_THEN `&0 < B` ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  EXISTS_TAC `min r0 (min d1 (e / B))` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_DIV] THEN
  X_GEN_TAC `r:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `dist(s + Cx r,s) = r /\ dist(s,s + Cx r) = r /\ ~(s + Cx r = s)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[dist; COMPLEX_RING `(s + Cx r) - s = Cx r`;
                COMPLEX_RING `s - (s + Cx r) = --Cx r`; NORM_NEG;
                COMPLEX_NORM_CX; COMPLEX_RING `s + x = s <=> x = Cx(&0)`;
                CX_INJ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "pole" (MP_TAC o SPEC `s + Cx r`) THEN
  ASM_REWRITE_TAC[IN_BALL] THEN STRIP_TAC THEN
  REMOVE_THEN "cont" (MP_TAC o SPEC `s + Cx r`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `erh_hecke_prime_f (k:A ring) om (s + Cx r) =
    Cx(real_of_int(erh_hecke_res k om s) / r) +
    ((h:complex->complex)(s + Cx r) - erh_hecke_prime_e k om (s + Cx r))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[erh_hecke_prime_f; COMPLEX_RING `(s + Cx r) - s = Cx r`;
                    CX_DIV] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[RE_ADD; RE_CX] THEN
  ABBREV_TAC `z = (h:complex->complex)(s + Cx r) -
                  erh_hecke_prime_e (k:A ring) om (s + Cx r)` THEN
  ABBREV_TAC `a = real_of_int(erh_hecke_res (k:A ring) om s)` THEN
  SUBGOAL_THEN `r * (a / r + Re z) - a = r * Re z` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  TRANS_TAC REAL_LET_TRANS `(r:real) * B` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> abs r = r`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(SPEC_ALL COMPLEX_NORM_GE_RE_IM) THEN
    UNDISCH_TAC `dist(z:complex,
                      (h:complex->complex) s - erh_hecke_prime_e (k:A ring) om s) < &1` THEN
    EXPAND_TAC "B" THEN CONV_TAC NORM_ARITH;
    UNDISCH_TAC `r < e / B` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ]]);;
(* ------------------------------------------------------------------------- *)
(* The 3-4-1 positivity and the edge.                                        *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_PRIME_LOCAL_NONNEG = prove
 (`!(k:A ring) om P z.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ norm z = &1
        ==> &0 <= &3 + &4 * Re(erh_hecke_euler k om P * z) +
                  Re(erh_hecke_euler k (\x. om x pow 2) P * z pow 2)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `erh_hecke_euler (k:A ring) om P = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; RE_CX] THEN
    SUBGOAL_THEN
     `norm(erh_hecke_euler (k:A ring) (\x. om x pow 2) P * z pow 2) <= &1`
    MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
      ASM_SMT_TAC[ERH_HECKE_EULER_NORM_LE; ERH_HECKE_FINITE_ORDER_POW];
      ALL_TAC] THEN
    ASM_SMT_TAC[COMPLEX_NORM_GE_RE_IM];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_unramified_at k om (P:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_hecke_euler];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_HECKE_EULER_POW; GSYM COMPLEX_POW_MUL] THEN
  SUBGOAL_THEN `norm(erh_hecke_euler (k:A ring) om P * z) <= &1` MP_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_MUL; ERH_HECKE_EULER_NORM_LE];
    ALL_TAC] THEN
  SPEC_TAC(`erh_hecke_euler (k:A ring) om P * z`,`w:complex`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `Re w pow 2 + Im w pow 2 <= &1` MP_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SQNORM; NORM_POS_LE; REAL_LE_LMUL];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_2; complex_mul; RE] THEN
  MP_TAC(SPEC `&1 + Re w` REAL_LE_SQUARE) THEN REWRITE_TAC[REAL_POW_2] THEN
  REAL_ARITH_TAC);;

let ERH_HECKE_PRIME_VSUM_COMBO = prove
 (`!s (f:B->complex) g h c1 c2 c3.
        FINITE s
        ==> Cx(&3) * (vsum s f * c1) + Cx(&4) * (vsum s g * c2) +
            vsum s h * c3 =
            vsum s (\x. Cx(&3) * (f x * c1) + Cx(&4) * (g x * c2) + h x * c3)`,
  SIMP_TAC[VSUM_ADD; VSUM_COMPLEX_LMUL; VSUM_COMPLEX_RMUL]);;
let ERH_HECKE_PRIME_COMBO_TERM = prove
 (`!(k:A ring) om s r p.
        number_field k /\ finite_order_hecke_character k om /\
        Re s = &1 /\ prime p
        ==> &0 <= Re(Cx(&3) * (erh_hecke_weight k (\x. Cx(&1)) p * Cx(log(&p)) *
                               cexp(--(Cx(&1) + Cx r) * Cx(log(&p)))) +
                     Cx(&4) * (erh_hecke_weight k om p * Cx(log(&p)) *
                               cexp(--(s + Cx r) * Cx(log(&p)))) +
                     erh_hecke_weight k (\x. om x pow 2) p * Cx(log(&p)) *
                     cexp(--((Cx(&2) * s - Cx(&1)) + Cx r) * Cx(log(&p))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `l = log(&p)` THEN
  ABBREV_TAC `z = cexp((Cx(&1) - s) * Cx l)` THEN
  ABBREV_TAC `e0 = exp(--(&1 + r) * l)` THEN
  SUBGOAL_THEN
   `cexp(--(Cx(&1) + Cx r) * Cx l) = Cx e0 /\
    cexp(--(s + Cx r) * Cx l) = Cx e0 * z /\
    cexp(--((Cx(&2) * s - Cx(&1)) + Cx r) * Cx l) = Cx e0 * z pow 2`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "e0" THEN EXPAND_TAC "z" THEN
    REWRITE_TAC[CX_EXP; GSYM CEXP_N; GSYM CEXP_ADD; CX_MUL; CX_NEG; CX_ADD] THEN
    REPEAT CONJ_TAC THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[erh_hecke_weight; ERH_HECKE_EULER_ONE; ERH_HECKE_PRIME_VSUM_COMBO;
    ERH_HECKE_ONES_FINITE; RE_VSUM] THEN
  MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[ERH_HECKE_MEM_ONES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(&3) * (Cx(&1) * Cx l * Cx e0) +
    Cx(&4) * (erh_hecke_euler (k:A ring) om P * Cx l * Cx e0 * z) +
    erh_hecke_euler k (\x. om x pow 2) P * Cx l * Cx e0 * z pow 2 =
    Cx(l * e0) * (Cx(&3) + Cx(&4) * (erh_hecke_euler k om P * z) +
                  erh_hecke_euler k (\x. om x pow 2) P * z pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SMT_TAC[RE_MUL_CX; RE_ADD; RE_CX; REAL_LE_MUL; ERH_HECKE_PRIME_LOCAL_NONNEG; LOG_POS;
    PRIME_GE_2; REAL_EXP_POS_LE; NORM_CEXP; RE_SUB; REAL_EXP_0]);;
let ERH_HECKE_PRIME_COMBO = prove
 (`!(k:A ring) om s r.
        number_field k /\ finite_order_hecke_character k om /\
        Re s = &1 /\ &0 < r
        ==> &0 <= &3 * Re(erh_hecke_prime_f k (\x. Cx(&1)) (Cx(&1) + Cx r)) +
                  &4 * Re(erh_hecke_prime_f k om (s + Cx r)) +
                  Re(erh_hecke_prime_f k (\x. om x pow 2)
                       ((Cx(&2) * s - Cx(&1)) + Cx r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:adele. Cx(&1)`;
                 `Cx(&1) + Cx r`] ERH_HECKE_PRIME_F_SUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `om:adele->complex`; `s + Cx r`] ERH_HECKE_PRIME_F_SUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:adele. (om:adele->complex) x pow 2`;
                 `(Cx(&2) * s - Cx(&1)) + Cx r`] ERH_HECKE_PRIME_F_SUM) THEN
  ASM_SIMP_TAC[ERH_HECKE_FINITE_ORDER_ONE; ERH_HECKE_FINITE_ORDER_POW; RE_ADD; RE_SUB; RE_MUL_CX;
    RE_CX] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC `F1 = erh_hecke_prime_f (k:A ring) (\x. Cx(&1)) (Cx(&1) + Cx r)` THEN
  ABBREV_TAC `F2 = erh_hecke_prime_f (k:A ring) om (s + Cx r)` THEN
  ABBREV_TAC `F3 = erh_hecke_prime_f (k:A ring) (\x. om x pow 2)
                     ((Cx(&2) * s - Cx(&1)) + Cx r)` THEN
  SUBGOAL_THEN
   `((\p. Cx(&3) * (erh_hecke_weight (k:A ring) (\x. Cx(&1)) p * Cx(log(&p)) *
                    cexp(--(Cx(&1) + Cx r) * Cx(log(&p)))) +
          Cx(&4) * (erh_hecke_weight k om p * Cx(log(&p)) *
                    cexp(--(s + Cx r) * Cx(log(&p)))) +
          erh_hecke_weight k (\x. om x pow 2) p * Cx(log(&p)) *
          cexp(--((Cx(&2) * s - Cx(&1)) + Cx r) * Cx(log(&p))))
     sums (Cx(&3) * F1 + Cx(&4) * F2 + F3)) {p | prime p}`
  MP_TAC THENL
   [ASM_SIMP_TAC[SERIES_ADD; SERIES_COMPLEX_LMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_SUMS_RE; RE_ADD; RE_MUL_CX; REAL_SERIES_POS; o_DEF;
    ERH_HECKE_PRIME_COMBO_TERM]);;
let ERH_HECKE_PRIME_RES_NONPOS = prove
 (`!(k:A ring) om s.
        number_field k /\ finite_order_hecke_character k om /\ ~(s = Cx(&1))
        ==> erh_hecke_res k om s <= &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `erh_hecke_l (k:A ring) om {} analytic_on {s} /\
    ~(eventually (\w. erh_hecke_l (k:A ring) om {} w = Cx(&0)) (at s))`
  MP_TAC THENL
   [ASM_SIMP_TAC[ERH_HECKE_L_NOT_EVENTUALLY_ZERO; ERH_HECKE_L_ANALYTIC_OFF_ONE;
                 FINITE_EMPTY; EMPTY_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[erh_hecke_res; INT_NEG_LE0] THEN
  SPEC_TAC(`erh_hecke_l (k:A ring) om {}`,`L:complex->complex`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(L:complex->complex) s = Cx(&0)` THENL
   [ALL_TAC;
    ASM_SMT_TAC[ERH_HECKE_MERO_ORDER_ANALYTIC]] THEN
  UNDISCH_TAC `(L:complex->complex) analytic_on {s}` THEN
  GEN_REWRITE_TAC LAND_CONV [analytic_on] THEN
  REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`L:complex->complex`; `ball(s:complex,e)`; `s:complex`]
    HOLOMORPHIC_FACTOR_ZERO_NONCONSTANT) THEN
  ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; CENTRE_IN_BALL] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AT; IN_BALL; CENTRE_IN_BALL; DIST_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:complex->complex`; `r:real`; `m:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `erh_hecke_mero_order L s = &m` SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_MERO_ORDER_UNIQUE THEN
    EXISTS_TAC `g:complex->complex` THEN
    ASM_SMT_TAC[CENTRE_IN_BALL; COMPLEX_ZPOW_NUM; analytic_on; EVENTUALLY_AT; IN_BALL; DIST_SYM];
    REWRITE_TAC[INT_POS]]);;
let ERH_HECKE_PRIME_EDGE = prove
 (`!(k:A ring) om s.
        number_field k /\ finite_order_hecke_character k om /\
        Re s = &1 /\ ~(s = Cx(&1))
        ==> erh_hecke_res k om s = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `erh_hecke_res (k:A ring) om s <= &0 /\
    erh_hecke_res (k:A ring) (\x. om x pow 2) (Cx(&2) * s - Cx(&1)) <= &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ERH_HECKE_PRIME_RES_NONPOS THEN
    ASM_SIMP_TAC[ERH_HECKE_FINITE_ORDER_POW] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(s = Cx(&1))` THEN REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `--(&1) < real_of_int(erh_hecke_res (k:A ring) om s)` MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_neg_th; GSYM int_lt] THEN
    ASM_INT_ARITH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:adele. Cx(&1)`;
                 `Cx(&1)`; `&1 / &8`] ERH_HECKE_PRIME_LIMIT) THEN
  ASM_SIMP_TAC[ERH_HECKE_FINITE_ORDER_ONE; RE_CX; int_of_num_th; ERH_HECKE_RES_ONE;
    ERH_HECKE_TRIVIAL_ONE] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `om:adele->complex`;
                 `s:complex`; `&1 / &8`] ERH_HECKE_PRIME_LIMIT) THEN
  ASM_SIMP_TAC[] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:adele. (om:adele->complex) x pow 2`;
                 `Cx(&2) * s - Cx(&1)`; `&1 / &8`] ERH_HECKE_PRIME_LIMIT) THEN
  ASM_SIMP_TAC[ERH_HECKE_FINITE_ORDER_POW; RE_SUB; RE_MUL_CX; RE_CX] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `r = min d1 (min d2 d3) / &2` THEN
  SUBGOAL_THEN `&0 < r /\ r < d1 /\ r < d2 /\ r < d3` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ERH_HECKE_PRIME_COMBO) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_MUL o
    CONJ (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < r`))) THEN
  ASM_SMT_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Nonvanishing on Re s >= 1 away from 1.                                    *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_L_NONVANISHING = prove
 (`!(k:A ring) om S s.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        &1 <= Re s /\ ~(s = Cx(&1))
        ==> ~(erh_hecke_l k om S s = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ERH_HECKE_L_EXCISE] THEN
  ASM_SMT_TAC[COMPLEX_ENTIRE; CPRODUCT_EQ_0; ERH_HECKE_L_NONZERO; FINITE_EMPTY;
    ERH_HECKE_MERO_ORDER_EQ_0; ERH_HECKE_L_MERO_NF; ERH_HECKE_L_NOT_EVENTUALLY_ZERO;
    ERH_HECKE_PRIME_EDGE; erh_hecke_res; ERH_HECKE_L_DEN_NONZERO]);;
(* ------------------------------------------------------------------------- *)
(* The residues on Re s >= 1.                                                *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_RESIDUE = prove
 (`!(k:A ring) om s.
        number_field k /\ finite_order_hecke_character k om /\ &1 <= Re s
        ==> erh_hecke_res k om s =
            if s = Cx(&1) /\ erh_hecke_trivial k om then &1 else &0`,
  ASM_SMT_TAC[ERH_HECKE_RES_ONE; erh_hecke_res; ERH_HECKE_MERO_ORDER_ANALYTIC;
    ERH_HECKE_L_ANALYTIC_OFF_ONE; ERH_HECKE_L_NONVANISHING; FINITE_EMPTY]);;
(* ------------------------------------------------------------------------- *)
(* Boundary behaviour of the degree-one prime sum.                           *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_BOUNDARY = prove
 (`!(k:A ring) om.
        number_field k /\ finite_order_hecke_character k om
        ==> erh_hecke_boundary_at (erh_hecke_weight k om)
              (if erh_hecke_trivial k om then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_boundary_at] THEN
  SUBGOAL_THEN
   `(if erh_hecke_trivial (k:A ring) om then Cx(&1) else Cx(&0)) =
    Cx(real_of_int(erh_hecke_res (k:A ring) om (Cx(&1))))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_RES_ONE];
    ALL_TAC] THEN
  EXISTS_TAC
   `\s. (if s = Cx(&1) then erh_hecke_prime_reg (k:A ring) om (Cx(&1))
         else erh_hecke_prime_nld k om s - Cx(real_of_int(erh_hecke_res k om (Cx(&1)))) / (s - Cx(&1))) -
        erh_hecke_prime_e k om s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `{s:complex | &1 / &2 < Re s}` THEN
      ASM_SIMP_TAC[ERH_HECKE_PRIME_E_PROPS; IN_ELIM_THM; GSYM real_gt; OPEN_HALFSPACE_RE_GT] THEN
      ASM_REAL_ARITH_TAC] THEN
    ASM_CASES_TAC `w = Cx(&1)` THENL
     [ASM_SMT_TAC[ERH_HECKE_PRIME_POLE; CONTINUOUS_TRANSFORM_AT; COMPLEX_SUB_REFL;
        ERH_HECKE_PRIME_DIV_ZERO; COMPLEX_SUB_RZERO; IN_BALL; DIST_SYM; ERH_HECKE_PRIME_REG_EQ;
        COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT; ANALYTIC_ON_IMP_DIFFERENTIABLE_AT;
        ERH_HECKE_PRIME_REG_ANALYTIC];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_TRANSFORM_AT THEN
    EXISTS_TAC `\s. erh_hecke_prime_nld (k:A ring) om s - Cx(real_of_int(erh_hecke_res k om (Cx(&1)))) / (s - Cx(&1))` THEN
    EXISTS_TAC `dist(w:complex,Cx(&1))` THEN
    ASM_SIMP_TAC[DIST_POS_LT] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[DIST_SYM];
      MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN
        ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT; ANALYTIC_ON_IMP_DIFFERENTIABLE_AT;
          ERH_HECKE_PRIME_NLD_ANALYTIC; ERH_HECKE_L_ANALYTIC_OFF_ONE; ERH_HECKE_L_NONVANISHING;
          FINITE_EMPTY];
        ASM_SIMP_TAC[CONTINUOUS_COMPLEX_DIV_AT; CONTINUOUS_CONST; COMPLEX_SUB_0; CONTINUOUS_SUB;
          CONTINUOUS_AT_ID]]];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
     [ASM_SMT_TAC[RE_CX];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(erh_hecke_prime_nld (k:A ring) om s - Cx(real_of_int(erh_hecke_res k om (Cx(&1)))) / (s - Cx(&1)) -
       erh_hecke_prime_e k om s) + Cx(real_of_int(erh_hecke_res k om (Cx(&1)))) / (s - Cx(&1)) =
      erh_hecke_prime_f k om s`
    SUBST1_TAC THENL
     [REWRITE_TAC[erh_hecke_prime_f] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC ERH_HECKE_PRIME_F_SUM THEN ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* Internal: the regular part on Re s > 1, and the shift identity.           *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_PRIME_REG_RIGHT = prove
 (`!(k:A ring) om w.
        number_field k /\ finite_order_hecke_character k om /\ &1 < Re w
        ==> erh_hecke_prime_reg k om analytic_on {w}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. &1 < Re u
        ==> erh_hecke_l (k:A ring) om {} analytic_on {u} /\
            ~(erh_hecke_l (k:A ring) om {} u = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_L_NONZERO; FINITE_EMPTY; ERH_HECKE_L_ANALYTIC_OFF_ONE;
     RE_CX];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ERH_HECKE_PRIME_NLD_ANALYTIC) THEN
  ASM_SIMP_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [analytic_on] THEN
  REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  EXISTS_TAC `min e (Re w - &1)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_SUB_LT] THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC `erh_hecke_prime_nld (k:A ring) om` THEN ASM_SMT_TAC[IN_BALL; COMPLEX_NORM_GE_RE_IM;
    dist; RE_SUB; ERH_HECKE_PRIME_REG_EQ; HOLOMORPHIC_ON_SUBSET]);;

let ERH_HECKE_PRIME_SUMMAND_DIFF = prove
 (`!w z p.
        1 <= p
        ==> (w * Cx(rh_primes_d_log p)) * cexp((Cx(&1) - z) * Cx(log(&p))) =
            w * Cx(log(&p)) * cexp(--z * Cx(log(&p))) -
            w * Cx(log(&p)) * cexp(--(z + Cx(&1)) * Cx(log(&p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `cexp((Cx(&1) - z) * Cx(log(&p))) =
    Cx(&p) * cexp(--z * Cx(log(&p))) /\
    cexp(--(z + Cx(&1)) * Cx(log(&p))) =
    cexp(--z * Cx(log(&p))) * inv(Cx(&p))`
  (fun th -> REWRITE_TAC[th]) THENL
   [SUBGOAL_THEN `Cx(&p) = cexp(Cx(log(&p)))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM CX_EXP; EXP_LOG]; ALL_TAC] THEN
    REWRITE_TAC[GSYM CEXP_NEG; GSYM CEXP_ADD] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[rh_primes_d_log; CX_MUL; CX_DIV; CX_SUB; CX_POW] THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SPEC_TAC(`cexp(--z * Cx(log(&p)))`,`x:complex`) THEN
  SPEC_TAC(`Cx(log(&p))`,`l:complex`) THEN
  SPEC_TAC(`Cx(&p)`,`c:complex`) THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;
(* ------------------------------------------------------------------------- *)
(* The prime series with the local weights continues to Re s > 1/2 with      *)
(* simple poles, residues minus the orders of L.                             *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_HAS_RESIDUES = prove
 (`!(k:A ring) om.
        number_field k /\ finite_order_hecke_character k om
        ==> rh_primes_has_residues
              (\p. erh_hecke_weight k om p * Cx(rh_primes_d_log p))
              (\s. Cx(real_of_int(erh_hecke_res k om s)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_primes_has_residues] THEN
  SUBGOAL_THEN
   `!z. &1 < Re z
        ==> erh_hecke_res (k:A ring) om z = &0 /\
            erh_hecke_prime_reg k om z = erh_hecke_prime_nld k om z`
  (LABEL_TAC "right") THENL
   [ASM_SMT_TAC[ERH_HECKE_PRIME_REG_EQ; ERH_HECKE_L_NONZERO; FINITE_EMPTY;
     ERH_HECKE_L_ANALYTIC_OFF_ONE; RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. &1 / &2 < Re z ==> erh_hecke_prime_e (k:A ring) om analytic_on {z}`
  (LABEL_TAC "E") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
    EXISTS_TAC `{s:complex | &1 / &2 < Re s}` THEN
    ASM_SIMP_TAC[SING_SUBSET; IN_ELIM_THM; ANALYTIC_ON_OPEN; GSYM real_gt;
      OPEN_HALFSPACE_RE_GT] THEN
    REWRITE_TAC[real_gt] THEN ASM_SIMP_TAC[ERH_HECKE_PRIME_E_PROPS];
    ALL_TAC] THEN
  EXISTS_TAC
   `\s. (erh_hecke_prime_reg (k:A ring) om s - erh_hecke_prime_e k om s) -
        (erh_hecke_prime_reg k om (s + Cx(&1)) -
         erh_hecke_prime_e k om (s + Cx(&1)))` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\s. ((erh_hecke_prime_reg (k:A ring) om s - erh_hecke_prime_e k om s) -
            (erh_hecke_prime_reg k om (s + Cx(&1)) -
             erh_hecke_prime_e k om (s + Cx(&1)))) -
           Cx(real_of_int(erh_hecke_res k om z)) / (s - z)) =
      (\s. ((erh_hecke_prime_reg k om s -
             Cx(real_of_int(erh_hecke_res k om z)) / (s - z)) -
            erh_hecke_prime_e k om s) -
           (erh_hecke_prime_reg k om (s + Cx(&1)) -
            erh_hecke_prime_e k om (s + Cx(&1))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC ANALYTIC_ON_SUB THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ANALYTIC_ON_SUB; ERH_HECKE_PRIME_REG_ANALYTIC; ETA_AX];
      SUBGOAL_THEN `&1 < Re(z + Cx(&1))` ASSUME_TAC THENL
       [REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC ANALYTIC_ON_SUB THEN CONJ_TAC THEN
      ONCE_REWRITE_TAC[GSYM o_DEF] THEN
      MATCH_MP_TAC ANALYTIC_ON_COMPOSE THEN
      SIMP_TAC[ANALYTIC_ON_ADD; ANALYTIC_ON_ID; ANALYTIC_ON_CONST;
               IMAGE_CLAUSES] THEN
      ASM_SIMP_TAC[ERH_HECKE_PRIME_REG_RIGHT; REAL_ARITH
        `&1 < x ==> &1 / &2 < x`]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "right" (fun th ->
      MP_TAC(SPEC `z + Cx(&1)` th) THEN MP_TAC(SPEC `z:complex` th)) THEN
    ASM_REWRITE_TAC[RE_ADD; RE_CX] THEN STRIP_TAC THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[int_of_num_th; GSYM erh_hecke_prime_f] THEN
    MP_TAC(ISPECL
     [`\p. erh_hecke_weight (k:A ring) om p * Cx(log(&p)) *
           cexp(--z * Cx(log(&p)))`;
      `erh_hecke_prime_f (k:A ring) om z`;
      `\p. erh_hecke_weight (k:A ring) om p * Cx(log(&p)) *
           cexp(--(z + Cx(&1)) * Cx(log(&p)))`;
      `erh_hecke_prime_f (k:A ring) om (z + Cx(&1))`;
      `{p | prime p}`] SERIES_SUB) THEN
    ASM_SIMP_TAC[ERH_HECKE_PRIME_F_SUM; RE_ADD; RE_CX;
                 REAL_ARITH `&1 < x ==> &1 < x + &1`] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ERH_HECKE_PRIME_SUMMAND_DIFF THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC]);;
