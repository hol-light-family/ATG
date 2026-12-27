(* ========================================================================= *)
(* Hilbert's tenth problem over Q: soundness of the condition C(P1,P2;xi).   *)
(*                                                                           *)
(* In the notation of H10/defs.ml: h10_pt n is the point of index n of the   *)
(* group Gamma on the curve E: y^2 = x^3 - d^2 x over Q(sqrt 2); L is the    *)
(* field Q(sqrt 2, i); a triple of auxiliary points passes at a prime ideal  *)
(* P of L if its nine test values lie in P (h10_passes); and                 *)
(* h10_cond (P1,P2) xi is the condition C(P1,P2;xi) of M. Bhargava and       *)
(* A. Burungale, "A Diophantine definition of Z in Q" (arXiv 2611.16130),    *)
(* Definition 5.3, at precision one. This file proves their Lemma 5.4 in     *)
(* that form, for P1 = h10_pt n1 and P2 = h10_pt n2.                         *)
(*                                                                           *)
(* - H10_PASSES_DIVIDES: if a triple passes at a prime ideal P of L over the *)
(*   rational prime p, then p divides n1^2 - n2. This is the local test      *)
(*   NF_EC_GAUSS_LOCAL_TEST of Elliptic/gausslocal.ml for the points         *)
(*   U_j = [c_j]P0 of E and V_j = sigma(P_j - U_j) = [n_j - c_j]sigma(P0) of *)
(*   the conjugate curve, with n_0 = 1. No prime is excluded.                *)
(*                                                                           *)
(* - H10_COND_PASSES: if C(P1,P2;xi) holds and p is a contact prime of xi (a *)
(*   prime not dividing 14 at which G(xi) has an odd positive valuation w),  *)
(*   then some triple passes at some prime ideal of L over p. Otherwise, at  *)
(*   every prime P over p, each product W_k of the nine values of            *)
(*   H_R(X) = R / (R + X^2), R = 14 G(xi), would lie in P^w: the valuation   *)
(*   of R at P is the odd number w, so every factor is P-integral and a      *)
(*   factor with X outside P lies in P^w. The product of the 1 - W_k would   *)
(*   then be congruent to 1 modulo P^w at every P over p, its norm would be  *)
(*   congruent to 1 modulo p^w, so p^w would divide w0, and                  *)
(*   c = 2 R / (R + w0^2)^2 would have the valuation -w at p, odd and        *)
(*   negative. The equation (1 - c)(s^4 - c^2)(t^4 - c^2) = z^2 forbids that *)
(*   (H10_SQDENOM_NECESSARY).                                                *)
(*                                                                           *)
(* - H10_COND_CONTACT: hence every contact prime of xi divides n1^2 - n2.    *)
(*   H10_COND_HEIGHT: if moreover n1^2 is not n2, the height of xi is at     *)
(*   most C |n1^2 - n2| for every C with h10_height_bound C                  *)
(*   (H10_CONTACT_HEIGHT).                                                   *)
(* ========================================================================= *)

needs "Elliptic/h10curve.ml";;
needs "Elliptic/monsky.ml";;
needs "Elliptic/gausslocal.ml";;
needs "Elliptic/nfpmult.ml";;
needs "H10/defs.ml";;
needs "H10/lprimes.ml";;
needs "H10/sqdenom.ml";;
needs "H10/model.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The two curves and the automorphism iota over L in the shape of the       *)
(* general theorems; the coefficients are integers of L; the base points     *)
(* P0 and sigma(P0); the auxiliary points and their conjugate partners as    *)
(* Gaussian multiples of the base points.                                    *)
(* ------------------------------------------------------------------------- *)

let GAD_COEFF = prove
 (`(!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
        ~(P = {ring_0 sqrt2i_field})
        ==> nf_pint sqrt2i_field P ((-- &11243,&7950),(&0,&0)) /\
            nf_pint sqrt2i_field P ((-- &11243,-- &7950),(&0,&0))) /\
   ~(((-- &11243,&7950),(&0,&0)) = ring_0 sqrt2i_field) /\
   ~(((-- &11243,-- &7950),(&0,&0)) = ring_0 sqrt2i_field)`,
  CONJ_TAC THENL
   [ASM_SMT_TAC[NF_PINT_INTEGER; SQRT2I_FIELD_NUMBER_FIELD; SQRT2I_EMBED;
     SWG_CARRIER; SWG_INTEGERS];
    REWRITE_TAC[SQRT2I_FIELD_CLAUSES; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

let GAD_BASE = prove
 (`ec_curve
    (sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,
     ring_0 sqrt2i_field,((-- &11243,&7950),(&0,&0)),ring_0 sqrt2i_field)
    (h10_lift(h10_pt(&1))) /\
   ec_curve
    (sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,
     ring_0 sqrt2i_field,((-- &11243,-- &7950),(&0,&0)),
     ring_0 sqrt2i_field)
    (ec_map sqrt2i_sigma (h10_lift(h10_pt(&1))))`,
  REWRITE_TAC[GSYM HMD_SHAPES; CONJUNCT1 H10_AUX_PT; H10_AUX_CURVE]);;

let GAD_EQNS = prove
 (`(!a b. h10_aux(a,b) =
          ec_aut_comb
           (sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,
            ring_0 sqrt2i_field,((-- &11243,&7950),(&0,&0)),
            ring_0 sqrt2i_field)
           (((&0,&0),(&1,&0)),ring_0 sqrt2i_field,ring_0 sqrt2i_field,
            ring_0 sqrt2i_field)
           (a,b) (h10_lift(h10_pt(&1)))) /\
   (!n a b. h10_cpt (h10_pt n) (h10_aux(a,b)) =
            ec_aut_comb
             (sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,
              ring_0 sqrt2i_field,((-- &11243,-- &7950),(&0,&0)),
              ring_0 sqrt2i_field)
             (((&0,&0),(&1,&0)),ring_0 sqrt2i_field,ring_0 sqrt2i_field,
              ring_0 sqrt2i_field)
             (n - a,--b) (ec_map sqrt2i_sigma (h10_lift(h10_pt(&1)))))`,
  ASM_SMT_TAC[h10_aux; HMD_SHAPES; H10_CPT_AUX]);;

(* ------------------------------------------------------------------------- *)
(* The local test: a passing triple forces p | n1^2 - n2.                    *)
(* ------------------------------------------------------------------------- *)

let GAD_AUX_EXISTS = prove
 (`!x. ?c. h10_aux x = h10_aux c`,
  MESON_TAC[]);;

let GAD_RHO = prove
 (`!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
       ~(P = {ring_0 sqrt2i_field})
       ==> (!c. nf_pmult sqrt2i_field P 1 (h10_rho (h10_aux c))
                ==> nf_ec_filt sqrt2i_field P 1 (h10_aux c)) /\
           (!n c. nf_pmult sqrt2i_field P 1
                    (h10_rho (h10_cpt (h10_pt n) (h10_aux c)))
                  ==> nf_ec_filt sqrt2i_field P 1
                        (h10_cpt (h10_pt n) (h10_aux c)))`,
  MESON_TAC[H10_RHO_FILT]);;

let GAD_LOCAL_TEST = prove
 (`!P p n1 n2 a0 b0 a1 b1 a2 b2.
        prime p /\
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ring_of_num sqrt2i_field p IN P /\
        h10_passes P (h10_pt n1,h10_pt n2)
                   (h10_aux(a0,b0),h10_aux(a1,b1),h10_aux(a2,b2))
        ==> (&p:int) divides (n1 pow 2 - n2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[h10_passes; h10_triple; h10_tvals; ALL; h10_tq;
              GAD_AUX_EXISTS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`; `p:num`]
    NF_PRIME_OVER) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD] THEN STRIP_TAC THEN
  MP_TAC(SPEC `P:(real#real)#(real#real)->bool` (CONJUNCT1 GAD_COEFF)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`;
    `((-- &11243,&7950),(&0,&0)):(real#real)#(real#real)`;
    `((-- &11243,-- &7950),(&0,&0)):(real#real)#(real#real)`;
    `((&0,&0),(&1,&0)):(real#real)#(real#real)`;
    `h10_lift(h10_pt(&1))`;
    `ec_map sqrt2i_sigma (h10_lift(h10_pt(&1)))`;
    `h10_aux(a0,b0)`; `h10_aux(a1,b1)`; `h10_aux(a2,b2)`;
    `h10_cpt (h10_pt(&1)) (h10_aux(a0,b0))`;
    `h10_cpt (h10_pt n1) (h10_aux(a1,b1))`;
    `h10_cpt (h10_pt n2) (h10_aux(a2,b2))`;
    `a0:int`; `b0:int`; `a1:int`; `b1:int`; `a2:int`; `b2:int`;
    `&1 - a0:int`; `--b0:int`; `n1 - a1:int`; `--b1:int`;
    `n2 - a2:int`; `--b2:int`; `n1:int`; `n2:int`]
   NF_EC_GAUSS_LOCAL_TEST) THEN
  ASM_SIMP_TAC[GSYM GAD_EQNS; SQRT2I_FIELD_NUMBER_FIELD; SQRT2I_I; GAD_COEFF;
    GAD_BASE; INT_ARITH `a + (n - a):int = n`; INT_ADD_RINV; GAD_RHO]);;

let H10_PASSES_DIVIDES = prove
 (`!P p n1 n2 u.
        prime p /\
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ring_of_num sqrt2i_field p IN P /\
        h10_passes P (h10_pt n1,h10_pt n2) u
        ==> (&p:int) divides (n1 pow 2 - n2)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [h10_passes]) THEN
  REWRITE_TAC[h10_triple; EXISTS_PAIR_THM] THEN STRIP_TAC THEN
  ASM_MESON_TAC[GAD_LOCAL_TEST]);;

(* ------------------------------------------------------------------------- *)
(* The product W of the values of H_R over the test values of a triple that  *)
(* does not pass at P lies in P^w, and then 1 - W is congruent to 1.         *)
(* ------------------------------------------------------------------------- *)

let GAD_W_PMULT = prove
 (`!P R w vals.
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ~(P = {ring_0 sqrt2i_field}) /\
        rational R /\ ~(R = &0) /\
        ~((&2:int) divides
          dedekind_valuation (ring_of_integers sqrt2i_field,sqrt2i_field) I P
            ((R,&0),(&0,&0))) /\
        &w <= dedekind_valuation
                (ring_of_integers sqrt2i_field,sqrt2i_field) I P
                ((R,&0),(&0,&0)) /\
        (!X. MEM X vals ==> X IN ring_carrier sqrt2i_field)
        ==> nf_pint sqrt2i_field P (h10_w R vals) /\
            (~ALL (nf_pmult sqrt2i_field P 1) vals
             ==> nf_pmult sqrt2i_field P w (h10_w R vals))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!X. MEM X vals
        ==> nf_pint sqrt2i_field P (h10_hr R X) /\
            (~nf_pmult sqrt2i_field P 1 X
             ==> nf_pmult sqrt2i_field P w (h10_hr R X))`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:(real#real)#(real#real)` THEN DISCH_TAC THEN
    REWRITE_TAC[h10_hr] THEN
    ASM_SMT_TAC[NF_PMULT_DIV_ADD_SQUARE; SQRT2I_FIELD_NUMBER_FIELD;
      SQRT2I_FIELD_CLAUSES; RATIONAL_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[h10_w] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NF_PINT_ITLIST_MUL; SQRT2I_FIELD_NUMBER_FIELD];
    REWRITE_TAC[GSYM ALL_MEM; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `X:(real#real)#(real#real)`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NF_PMULT_ITLIST_MUL THEN
    ASM_SMT_TAC[SQRT2I_FIELD_NUMBER_FIELD]]);;

let GAD_FACTOR = prove
 (`!P R w n1 n2 u.
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ~(P = {ring_0 sqrt2i_field}) /\
        rational R /\ ~(R = &0) /\
        ~((&2:int) divides
          dedekind_valuation (ring_of_integers sqrt2i_field,sqrt2i_field) I P
            ((R,&0),(&0,&0))) /\
        &w <= dedekind_valuation
                (ring_of_integers sqrt2i_field,sqrt2i_field) I P
                ((R,&0),(&0,&0)) /\
        h10_triple u /\ ~h10_passes P (h10_pt n1,h10_pt n2) u
        ==> ring_sub sqrt2i_field (ring_1 sqrt2i_field)
              (h10_w R (h10_tvals (h10_pt n1,h10_pt n2) u)) IN
            ring_carrier sqrt2i_field /\
            nf_pmult sqrt2i_field P w
              (ring_sub sqrt2i_field
                (ring_sub sqrt2i_field (ring_1 sqrt2i_field)
                   (h10_w R (h10_tvals (h10_pt n1,h10_pt n2) u)))
                (ring_1 sqrt2i_field))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[h10_passes] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~ALL (nf_pmult sqrt2i_field P 1) (h10_tvals (h10_pt n1,h10_pt n2) u)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`P:(real#real)#(real#real)->bool`; `R:real`; `w:num`;
    `h10_tvals (h10_pt n1,h10_pt n2) u`] GAD_W_PMULT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ALL_MEM; H10_TVALS_CARRIER];
    ALL_TAC] THEN
  SPEC_TAC(`h10_w R (h10_tvals (h10_pt n1,h10_pt n2) u)`,
           `W:(real#real)#(real#real)`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(W:(real#real)#(real#real)) IN ring_carrier sqrt2i_field`
  ASSUME_TAC THENL [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_1] THEN
  SUBGOAL_THEN
   `ring_sub sqrt2i_field
      (ring_sub sqrt2i_field (ring_1 sqrt2i_field) W)
      (ring_1 sqrt2i_field) =
    ring_neg sqrt2i_field W`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r x:A. x IN ring_carrier r
              ==> ring_sub r (ring_sub r (ring_1 r) x) (ring_1 r) =
                  ring_neg r x`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NF_PMULT_NEG THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If no triple passes at any prime over p, then p^w divides w0.             *)
(* ------------------------------------------------------------------------- *)

let GAD_W0_PMULT = prove
 (`!p R w n1 n2 us.
        prime p /\ ~(p = 2) /\ rational R /\ ~(R = &0) /\
        dedekind_valuation
          (ring_of_integers rational_field,rational_field) I
          (rat_prime p) R = &w /\
        ~((&2:int) divides &w) /\
        (!u. MEM u us ==> h10_triple u) /\
        (!P u. prime_ideal (ring_of_integers sqrt2i_field) P /\
               ring_of_num sqrt2i_field p IN P /\ MEM u us
               ==> ~h10_passes P (h10_pt n1,h10_pt n2) u)
        ==> nf_pmult rational_field (rat_prime p) w
              (h10_w0 R (h10_pt n1,h10_pt n2) us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[h10_w0] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
        ring_of_num sqrt2i_field p IN P
        ==> ITLIST
             (\u a. ring_mul sqrt2i_field
                     (ring_sub sqrt2i_field (ring_1 sqrt2i_field)
                        (h10_w R (h10_tvals (h10_pt n1,h10_pt n2) u))) a)
             us (ring_1 sqrt2i_field) IN ring_carrier sqrt2i_field /\
            nf_pmult sqrt2i_field P w
             (ring_sub sqrt2i_field
               (ITLIST
                 (\u a. ring_mul sqrt2i_field
                         (ring_sub sqrt2i_field (ring_1 sqrt2i_field)
                            (h10_w R (h10_tvals (h10_pt n1,h10_pt n2) u))) a)
                 us (ring_1 sqrt2i_field))
               (ring_1 sqrt2i_field))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:(real#real)#(real#real)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`;
                   `p:num`] NF_PRIME_OVER) THEN
    ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD] THEN STRIP_TAC THEN
    MATCH_MP_TAC NF_PMULT_ITLIST_MUL_ONE THEN
    ASM_SIMP_TAC[SQRT2I_FIELD_NUMBER_FIELD] THEN
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC GAD_FACTOR THEN
    ASM_SIMP_TAC[INT_LE_REFL; SQRT2I_VALUATION_RATIONAL];
    ALL_TAC] THEN
  ASM_SMT_TAC[SQRT2I_NORM_CONG_1; SQRT2I_PRIME_OVER_EXISTS; NF_PMULT_NEG;
    RATIONAL_FIELD_CLAUSES; REAL_NEG_SUB]);;

(* ------------------------------------------------------------------------- *)
(* At a contact prime p of xi the valuation of R = 14 G(xi) is odd and       *)
(* positive, and then c (R + w0^2)^2 = 2 R gives c the valuation -w.         *)
(* ------------------------------------------------------------------------- *)

let GAD_CONTACT = prove
 (`!xi p. rational xi /\ ~(h10_sextic xi = &0) /\ h10_contact xi p
          ==> prime p /\ ~(p = 2) /\
              rational(h10_r xi) /\ ~(h10_r xi = &0) /\
              ?w. 0 < w /\ ~((&2:int) divides &w) /\
                  dedekind_valuation
                    (ring_of_integers rational_field,rational_field) I
                    (rat_prime p) (h10_r xi) = &w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[h10_contact; h10_r] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ENTIRE; REAL_OF_NUM_EQ; ARITH_EQ; RATIONAL_CLOSED;
               H10_SEXTIC_RATIONAL] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(2 divides 14)` THEN REWRITE_TAC[divides] THEN
    EXISTS_TAC `7` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[SJL_VAL; INDEX_EQ_0; RATIONAL_NUM; H10_SEXTIC_RATIONAL;
    INT_OF_NUM_EXISTS; INT_LT_IMP_LE]);;

let GAD_C_VALUATION = prove
 (`!p R w0 c w.
        prime p /\ ~(p = 2) /\ rational R /\ ~(R = &0) /\ rational c /\
        dedekind_valuation
          (ring_of_integers rational_field,rational_field) I
          (rat_prime p) R = &w /\
        0 < w /\
        nf_pmult rational_field (rat_prime p) w w0 /\
        c * (R + w0 pow 2) pow 2 = &2 * R
        ==> ~(c = &0) /\
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) c = -- &w`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nf_pmult; IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SJL_VAL) THEN
  SUBGOAL_THEN `~(c = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `rational(R + w0 pow 2) /\ ~(R + w0 pow 2 = &0) /\
    dedekind_valuation (ring_of_integers rational_field,rational_field) I
      (rat_prime p) (R + w0 pow 2) = &w`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RATIONAL_CLOSED; SQDN_VAL_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p 2 = 0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INDEX_EQ_0; DIVIDES_PRIME_PRIME; PRIME_2]; ALL_TAC] THEN
  ASM_SMT_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Soundness of the condition, and the height bound.                         *)
(* ------------------------------------------------------------------------- *)

let H10_COND_PASSES = prove
 (`!n1 n2 xi p.
        h10_cond (h10_pt n1,h10_pt n2) xi /\ h10_contact xi p
        ==> ?P u. prime_ideal (ring_of_integers sqrt2i_field) P /\
                  ring_of_num sqrt2i_field p IN P /\
                  h10_passes P (h10_pt n1,h10_pt n2) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[h10_cond] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL GAD_CONTACT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `nf_pmult rational_field (rat_prime p) w
      (h10_w0 (h10_r xi) (h10_pt n1,h10_pt n2) us)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GAD_W0_PMULT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`p:num`; `h10_r xi`; `h10_w0 (h10_r xi) (h10_pt n1,h10_pt n2) us`;
    `c:real`; `w:num`] GAD_C_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL H10_SQDENOM_NECESSARY) THEN
  ASM_SMT_TAC[INT_DIVIDES_RNEG]);;

let H10_COND_CONTACT = prove
 (`!n1 n2 xi p.
        h10_cond (h10_pt n1,h10_pt n2) xi /\ h10_contact xi p
        ==> (&p:int) divides (n1 pow 2 - n2)`,
  ASM_SMT_TAC[H10_COND_PASSES; H10_PASSES_DIVIDES; h10_contact]);;

let H10_COND_HEIGHT = prove
 (`!C. h10_height_bound C
       ==> !n1 n2 xi.
              h10_cond (h10_pt n1,h10_pt n2) xi /\ ~(n1 pow 2 = n2)
              ==> &(rat_height xi) <=
                  C * real_of_int(abs(n1 pow 2 - n2))`,
  ASM_SMT_TAC[H10_CONTACT_HEIGHT; h10_cond; H10_COND_CONTACT]);;
