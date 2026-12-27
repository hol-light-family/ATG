(* ========================================================================= *)
(* The marginal interpolation (RH_MARGINAL_KERNELS): kernels (in the sense   *)
(* of the marginal bound) for integer signal families, from selector         *)
(* polynomials on Witt grids, with a constant excess number of fresh inputs. *)
(*                                                                           *)
(* Encoding. Kernels are those of RH/rh_marginal_kernel.ml (bare data with   *)
(* the predicate rh_marginal_kernel k Is Js Xs L M n m center old added      *)
(* poly; the field is k:A ring); Witt vectors, grids, the selector and the   *)
(* interpolation theorem those of Tensor/rh_marginal_witt_packing.ml and     *)
(* RH/rh_marginal_witt_interpolation.ml.                                     *)
(*  - The integers modulo q^e are integer_mod_ring (q EXP e) (residues as    *)
(*    integers); the coordinates are indexed by a finite set As:V->bool; the *)
(*    labels of the kernel, the functions from As to the residues, are the   *)
(*    type V->int with the label set cartesian_product As (residues of       *)
(*    integer_mod_ring (q EXP e)); the index sets are finite sets Is, Js.    *)
(*  - The integrality hypotheses (each L i and M j is an integer linear      *)
(*    form: L i v = sum over a of cf a times v a modulo q^e) are stated for  *)
(*    the labels v in the label set, with ring_sum, ring_mul and ring_of_int *)
(*    in integer_mod_ring (q EXP e).                                         *)
(*  - That there is a kernel for n and n + c is stated as: there are center, *)
(*    old, added, poly with the kernel predicate.                            *)
(*  - The other hypotheses are prime q, field k,                             *)
(*    algebraically_closed_field k, ring_char k = q, FINITE As, Is, Js.      *)
(*                                                                           *)
(* Internal lemmas: RH_MARGINAL_KERNELS_EVAL_SLOPE, RH_MARGINAL_KERNELS_PACK *)
(* (with RH_MARGINAL_KERNELS_ENC_SUM) and RH_MARGINAL_KERNELS_AT_POINT; the  *)
(* slope and the point of the proof are local abbreviations (sl, pt).        *)
(* The index set of the interpolation is the set of the INL i and INR j      *)
(* (RH_MARGINAL_KERNELS_PRODUCT_SUM_TYPE). In the kernel data of the proof   *)
(* old, added and poly are zero when the given residue tuples are not in the *)
(* carrier of integer_mod_ring (q EXP e), and center is zero off the         *)
(* summation set.                                                            *)
(*                                                                           *)
(* Priority: prioritize_num; integers and ring elements are typed.           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_marginal_kernel.ml";;
needs "RH/rh_marginal_witt_interpolation.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let RH_MARGINAL_KERNELS_SUM_TEST = prove
 (`(!i:I. (?i'. (INL:I->I+J) i = INL i') <=> T) /\
   (!j:J. (?i'. (INR:J->I+J) j = INL i') <=> F)`,
  REWRITE_TAC[sum_INJECTIVE; sum_DISTINCT] THEN MESON_TAC[]);;

let RH_MARGINAL_KERNELS_ENC_SUM = prove
 (`!q e m (k:A ring) grid enc (FF:B->num->int) s.
        rh_marginal_witt_packing_grid q e m k grid enc /\ FINITE s /\
        (!b. b IN s
             ==> FF b IN group_carrier
                          (product_group {i | i < m}
                             (\i. ring_additive_group
                                    (integer_mod_ring (q EXP e)))))
        ==> ring_sum (rh_marginal_witt_packing_witt q e k) s (\b. enc (FF b)) =
            enc (RESTRICTION {i | i < m}
                   (\i. ring_sum (integer_mod_ring (q EXP e)) s (\b. FF b i)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[rh_marginal_witt_packing_grid])
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`s:B->bool`; `FF:B->num->int`] o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] GROUP_SUM_HOMOMORPHIC_IMAGE)) THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_RESTRICT; o_DEF] THEN
  ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS; RESTRICTION_IN_CARTESIAN_PRODUCT;
    PRODUCT_GROUP; GROUP_SUM; GROUP_SUM_PRODUCT_GROUP_COMPONENT;
    ABELIAN_RING_ADDITIVE_GROUP; GROUP_SUM_RING_ADDITIVE_GROUP; RESTRICTION]);;

let RH_MARGINAL_KERNELS_PACK = prove
 (`!q e m (k:A ring) grid enc (As:V->bool) (cf:V->int) (Lf:(V->int)->int)
    (y:num->V->int).
        rh_marginal_witt_packing_grid q e m k grid enc /\ FINITE As /\
        (!v. v IN cartesian_product As
                    (\a. ring_carrier(integer_mod_ring(q EXP e)))
             ==> Lf v =
                 ring_sum (integer_mod_ring(q EXP e)) As
                   (\a. ring_mul (integer_mod_ring(q EXP e))
                          (ring_of_int (integer_mod_ring(q EXP e)) (cf a))
                          (v a))) /\
        (!i. i < m
             ==> y i IN cartesian_product As
                          (\a. ring_carrier(integer_mod_ring(q EXP e))))
        ==> ring_sum (rh_marginal_witt_packing_witt q e k) As
              (\a. ring_mul (rh_marginal_witt_packing_witt q e k)
                     (ring_of_int (rh_marginal_witt_packing_witt q e k) (cf a))
                     (rh_marginal_witt_packing_grid_vec m enc y a)) =
            enc (RESTRICTION {i | i < m} (Lf o y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o filter (not o is_forall o concl) o CONJUNCTS o
    GEN_REWRITE_RULE I [rh_marginal_witt_packing_grid]) THEN
  FIRST_ASSUM(ASSUME_TAC o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `!i a. i < m /\ a IN As
          ==> (y:num->V->int) i a IN ring_carrier(integer_mod_ring(q EXP e))`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `m:num`; `k:A ring`; `grid:A->bool`;
                 `enc:(num->int)->num->A`;
                 `\a:V. RESTRICTION {i | i < m}
                          (\i. ring_mul (integer_mod_ring(q EXP e))
                                 (ring_of_int (integer_mod_ring(q EXP e)) (cf a))
                                 ((y:num->V->int) i a))`;
                 `As:V->bool`] RH_MARGINAL_KERNELS_ENC_SUM) THEN
  ASM_SIMP_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
               IN_ELIM_THM; RING_MUL; RING_OF_INT] THEN
  MATCH_MP_TAC(MESON[] `(a:num->A) = a' /\ b = b' ==> a' = b ==> a = b'`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN
    REWRITE_TAC[rh_marginal_witt_packing_grid_vec] THEN
    FIRST_ASSUM(MP_TAC o ISPECL
     [`RESTRICTION {i | i < m} (\i. (y:num->V->int) i a)`; `(cf:V->int) a`] o
     MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_SIMP_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; IN_ELIM_THM;
                 RESTRICTION_IN_CARTESIAN_PRODUCT; GROUP_ZPOW_RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_PRODUCT_GROUP; RESTRICTION_EXTENSION; IN_ELIM_THM;
      RESTRICTION; GROUP_ZPOW_RING_ADDITIVE_GROUP];
    AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]]);;

let RH_MARGINAL_KERNELS_ENC_IN = prove
 (`!q e m (k:A ring) grid enc x.
        rh_marginal_witt_packing_grid q e m k grid enc /\
        (!i. i < m ==> x i IN ring_carrier(integer_mod_ring(q EXP e)))
        ==> enc (RESTRICTION {i | i < m} x) IN
            ring_carrier(rh_marginal_witt_packing_witt q e k)`,
  ASM_SIMP_TAC[rh_marginal_witt_packing_grid; group_homomorphism; SUBSET; FORALL_IN_IMAGE;
    PRODUCT_GROUP; RING_ADDITIVE_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM]);;

let RH_MARGINAL_KERNELS_VEC_IN = prove
 (`!q e m (k:A ring) grid enc (As:V->bool) (y:num->V->int) a.
        rh_marginal_witt_packing_grid q e m k grid enc /\
        (!i. i < m
             ==> y i IN cartesian_product As
                          (\a. ring_carrier(integer_mod_ring(q EXP e)))) /\
        a IN As
        ==> rh_marginal_witt_packing_grid_vec m enc y a IN
            ring_carrier(rh_marginal_witt_packing_witt q e k)`,
  ASM_SIMP_TAC[rh_marginal_witt_packing_grid_vec; RH_MARGINAL_KERNELS_ENC_IN;
    IN_CARTESIAN_PRODUCT]);;

let RH_MARGINAL_KERNELS_AT_POINT = prove
 (`!q e n (k:A ring) grid enc (As:V->bool) (cf:V->int) (Lf:(V->int)->int)
    (x:num->V->int) u TT.
        rh_marginal_witt_packing_grid q e n k grid enc /\ FINITE As /\
        (!v. v IN cartesian_product As
                    (\a. ring_carrier(integer_mod_ring(q EXP e)))
             ==> Lf v =
                 ring_sum (integer_mod_ring(q EXP e)) As
                   (\a. ring_mul (integer_mod_ring(q EXP e))
                          (ring_of_int (integer_mod_ring(q EXP e)) (cf a))
                          (v a))) /\
        (!i. i < n
             ==> x i IN cartesian_product As
                          (\a. ring_carrier(integer_mod_ring(q EXP e))) /\
                 u i IN cartesian_product As
                          (\a. ring_carrier(integer_mod_ring(q EXP e)))) /\
        TT IN ring_carrier(rh_marginal_witt_packing_witt q e k)
        ==> ring_sum (rh_marginal_witt_packing_witt q e k) As
              (\a. ring_mul (rh_marginal_witt_packing_witt q e k)
                     (ring_of_int (rh_marginal_witt_packing_witt q e k) (cf a))
                     (ring_add (rh_marginal_witt_packing_witt q e k)
                        (rh_marginal_witt_packing_grid_vec n enc u a)
                        (ring_mul (rh_marginal_witt_packing_witt q e k) TT
                           (rh_marginal_witt_packing_grid_vec n enc x a)))) =
            ring_add (rh_marginal_witt_packing_witt q e k)
              (enc (RESTRICTION {i | i < n} (Lf o u)))
              (ring_mul (rh_marginal_witt_packing_witt q e k) TT
                 (enc (RESTRICTION {i | i < n} (Lf o x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(INST [`n:num`,`m:num`; t,`y:num->V->int`]
    (SPEC_ALL RH_MARGINAL_KERNELS_PACK))) [`x:num->V->int`; `u:num->V->int`] THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  ABBREV_TAC `W = rh_marginal_witt_packing_witt q e (k:A ring)` THEN
  SUBGOAL_THEN
   `!a. a IN As
        ==> rh_marginal_witt_packing_grid_vec n enc (u:num->V->int) a IN
              ring_carrier W /\
            rh_marginal_witt_packing_grid_vec n enc (x:num->V->int) a IN
              ring_carrier (W:(num->A)ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MARGINAL_KERNELS_VEC_IN];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum W As (\a. ring_add W (ring_mul W (ring_of_int W
    ((cf:V->int) a)) (rh_marginal_witt_packing_grid_vec n enc (u:num->V->int) a))
    (ring_mul W (TT:num->A) (ring_mul W (ring_of_int W (cf a))
    (rh_marginal_witt_packing_grid_vec n enc (x:num->V->int) a))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    RING_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_ADD; RING_MUL; RING_OF_INT; RING_SUM_LMUL]);;

let RH_MARGINAL_KERNELS_MAP_CONST_EVAL = prove
 (`!q e (k:A ring) w t.
        prime q /\ t IN ring_carrier k /\
        w IN ring_carrier(rh_marginal_witt_packing_witt q e k)
        ==> rh_marginal_witt_packing_map e (\p. poly_eval k p t)
              (rh_marginal_witt_packing_map e (poly_const k) w) = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `k:A ring`; `w:num->A`]
    RH_MARGINAL_WITT_INTERP_WITT_COEFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[rh_marginal_witt_packing_map; RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[POLY_EVAL_CONST]);;

let RH_MARGINAL_KERNELS_EVAL_SLOPE = prove
 (`!q e n (k:A ring) u x z t.
        prime q /\ t IN ring_carrier k /\
        u IN ring_carrier(rh_marginal_witt_packing_witt q e k) /\
        x IN ring_carrier(rh_marginal_witt_packing_witt q e k) /\
        z IN ring_carrier(rh_marginal_witt_packing_witt q e k)
        ==> poly_eval k
              (rh_marginal_witt_packing_sel q e (poly_ring k (:1)) n
                 (ring_sub (rh_marginal_witt_packing_witt q e (poly_ring k (:1)))
                    (ring_add (rh_marginal_witt_packing_witt q e (poly_ring k (:1)))
                       (ring_mul (rh_marginal_witt_packing_witt q e (poly_ring k (:1)))
                          (rh_marginal_witt_packing_teich q e (poly_ring k (:1))
                             (poly_var k one))
                          (rh_marginal_witt_packing_map e (poly_const k) u))
                       (rh_marginal_witt_packing_map e (poly_const k) x))
                    (rh_marginal_witt_packing_map e (poly_const k) z))) t =
            rh_marginal_witt_packing_sel q e k n
              (ring_sub (rh_marginal_witt_packing_witt q e k)
                 (ring_add (rh_marginal_witt_packing_witt q e k)
                    (ring_mul (rh_marginal_witt_packing_witt q e k)
                       (rh_marginal_witt_packing_teich q e k t) u) x) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `t:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `poly_ring (k:A ring) (:1)`; `k:A ring`;
                 `\p. poly_eval (k:A ring) p t`] RH_MARGINAL_WITT_PACKING_MAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (BETA_RULE(ISPECL
     [`q:num`; `e:num`; `poly_ring (k:A ring) (:1)`; `k:A ring`;
      `\p. poly_eval (k:A ring) p t`] RH_MARGINAL_WITT_PACKING_MAP_SEL)) o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_SUB; RING_ADD; RING_MUL;
    RH_MARGINAL_WITT_PACKING_TEICH; POLY_VAR_UNIV; RH_MARGINAL_WITT_INTERP_C_CONST];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(GEN `w:num->A` (SPEC_ALL RH_MARGINAL_KERNELS_MAP_CONST_EVAL)) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`q:num`; `e:num`; `poly_ring (k:A ring) (:1)`; `k:A ring`;
                           `\p. poly_eval (k:A ring) p t`;
                           `poly_var (k:A ring) one`]
    RH_MARGINAL_WITT_PACKING_MAP_TEICH)) THEN
  ASM_SMT_TAC[POLY_VAR_UNIV; POLY_EVAL_VAR; RING_MUL; RING_ADD; RING_HOMOMORPHISM_SUB;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RH_MARGINAL_WITT_PACKING_TEICH;
      RH_MARGINAL_WITT_INTERP_C_CONST]);;

let RH_MARGINAL_KERNELS_PRODUCT_BOOLE = prove
 (`!(r:A ring) (P:K->bool) s.
        FINITE s
        ==> ring_product r s (\i. if P i then ring_1 r else ring_0 r) =
            if (!i. i IN s ==> P i) then ring_1 r else ring_0 r`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[RING_1; RING_0; RING_MUL_LID; RING_MUL_LZERO]);;

let RH_MARGINAL_KERNELS_PRODUCT_SUM_TYPE = prove
 (`!(r:A ring) (f:I+J->A) Is Js.
        FINITE Is /\ FINITE Js
        ==> ring_product r (IMAGE INL Is UNION IMAGE INR Js) f =
            ring_mul r (ring_product r Is (\i. f (INL i)))
                       (ring_product r Js (\j. f (INR j)))`,
  ASM_SMT_TAC[RING_PRODUCT_UNION; FINITE_IMAGE; DISJOINT; IN_IMAGE;
    RING_PRODUCT_IMAGE; o_DEF]);;

let RH_MARGINAL_KERNELS_COMBINE = prove
 (`!(k:A ring) (Ym:Y->bool) (kk:Y->A) (Is:I->bool) (Js:J->bool)
    (oldf:I->Y->A) (addf:J->Y->A) (FF:I+J->Y->A) (GG:I+J->A) (cen:Y->A).
        FINITE Is /\ FINITE Js /\
        (!y. y IN Ym ==> cen y = kk y) /\
        (!i y. i IN Is /\ y IN Ym ==> oldf i y = FF (INL i) y) /\
        (!j y. j IN Js /\ y IN Ym ==> addf j y = FF (INR j) y) /\
        ring_sum k Ym
          (\y. ring_mul k (kk y)
                 (ring_product k (IMAGE INL Is UNION IMAGE INR Js)
                    (\ij. FF ij y))) =
        ring_product k (IMAGE INL Is UNION IMAGE INR Js) GG
        ==> ring_sum k Ym
              (\y. ring_mul k (cen y)
                     (ring_mul k (ring_product k Is (\i. oldf i y))
                                 (ring_product k Js (\j. addf j y)))) =
            ring_mul k (ring_product k Is (\i. GG (INL i)))
                       (ring_product k Js (\j. GG (INR j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_MARGINAL_KERNELS_PRODUCT_SUM_TYPE] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `y:Y` THEN DISCH_TAC THEN ASM_SIMP_TAC[RH_MARGINAL_KERNELS_PRODUCT_SUM_TYPE]
    THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ]);;

let RH_MARGINAL_KERNELS_MUL3_ZERO = prove
 (`!(k:A ring) c a b.
        c IN ring_carrier k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        (a = ring_0 k \/ b = ring_0 k)
        ==> ring_mul k c (ring_mul k a b) = ring_0 k`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]);;

let RH_MARGINAL_KERNELS_COMBINE2 = prove
 (`!(k:A ring) (Ym:Y->bool) (kk:Y->A) (Is:I->bool) (Js:J->bool)
    (oldf:I->Y->A) (addf:J->Y->A) (FF:I+J->Y->A) (GG:I+J->A) (cen:Y->A)
    (GL:I->A) (GR:J->A).
        FINITE Is /\ FINITE Js /\
        (!y. y IN Ym ==> cen y = kk y) /\
        (!i y. i IN Is /\ y IN Ym ==> oldf i y = FF (INL i) y) /\
        (!j y. j IN Js /\ y IN Ym ==> addf j y = FF (INR j) y) /\
        (!i. i IN Is ==> GL i = GG (INL i)) /\
        (!j. j IN Js ==> GR j = GG (INR j))
        ==> ring_sum k Ym
              (\y. ring_mul k (kk y)
                     (ring_product k (IMAGE INL Is UNION IMAGE INR Js)
                        (\ij. FF ij y))) =
            ring_product k (IMAGE INL Is UNION IMAGE INR Js) GG
            ==> ring_sum k Ym
                  (\y. ring_mul k (cen y)
                         (ring_mul k (ring_product k Is (\i. oldf i y))
                                     (ring_product k Js (\j. addf j y)))) =
                ring_mul k (ring_product k Is GL) (ring_product k Js GR)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_KERNELS_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  BINOP_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[]);;

let RH_MARGINAL_KERNELS = prove
 (`!q e (k:A ring) (As:V->bool) (Is:I->bool) (Js:J->bool)
    (L:I->(V->int)->int) (M:J->(V->int)->int).
        prime q /\ field k /\ algebraically_closed_field k /\
        ring_char k = q /\ FINITE As /\ FINITE Is /\ FINITE Js /\
        (!i. i IN Is
             ==> ?cf:V->int.
                   !v. v IN cartesian_product As
                              (\a. ring_carrier(integer_mod_ring(q EXP e)))
                       ==> L i v =
                           ring_sum (integer_mod_ring(q EXP e)) As
                             (\a. ring_mul (integer_mod_ring(q EXP e))
                                    (ring_of_int (integer_mod_ring(q EXP e))
                                       (cf a))
                                    (v a))) /\
        (!j. j IN Js
             ==> ?cf:V->int.
                   !v. v IN cartesian_product As
                              (\a. ring_carrier(integer_mod_ring(q EXP e)))
                       ==> M j v =
                           ring_sum (integer_mod_ring(q EXP e)) As
                             (\a. ring_mul (integer_mod_ring(q EXP e))
                                    (ring_of_int (integer_mod_ring(q EXP e))
                                       (cf a))
                                    (v a)))
        ==> ?c. !n. ~(n = 0)
                    ==> ?center old added poly.
                          rh_marginal_kernel k Is Js
                            (cartesian_product As
                               (\a. ring_carrier(integer_mod_ring(q EXP e))))
                            L M n (n + c) center old added poly`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `mc:J->V->int` (LABEL_TAC "mc")) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `lc:I->V->int` (LABEL_TAC "lc")) THEN
  SUBGOAL_THEN
   `(!i v. i IN Is /\
           v IN cartesian_product As (\a. ring_carrier(integer_mod_ring(q EXP e)))
           ==> (L:I->(V->int)->int) i v IN ring_carrier(integer_mod_ring(q EXP e))) /\
    (!j v. j IN Js /\
           v IN cartesian_product As (\a. ring_carrier(integer_mod_ring(q EXP e)))
           ==> (M:J->(V->int)->int) j v IN ring_carrier(integer_mod_ring(q EXP e)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `k:A ring`; `As:V->bool`;
                 `IMAGE INL (Is:I->bool) UNION IMAGE INR (Js:J->bool)`;
                 `\ij:I+J. if (?i'. ij = INL i') then (lc:I->V->int) (OUTL ij)
                           else (mc:J->V->int) (OUTR ij)`]
    RH_MARGINAL_WITT_PACKING_INTERPOLATION) THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (LABEL_TAC "int")) THEN EXISTS_TAC `c:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_WITT_PACKING_GRID_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `grid:A->bool`
    (X_CHOOSE_TAC `enc:(num->int)->num->A`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] RH_MARGINAL_KERNELS_ENC_IN)) THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `n + c:num`; `k:A ring`]
    RH_MARGINAL_WITT_PACKING_GRID_NONEMPTY) THEN
  ASM_REWRITE_TAC[ADD_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `grid':A->bool`
    (X_CHOOSE_TAC `enc':(num->int)->num->A`)) THEN
  REMOVE_THEN "int" (MP_TAC o SPECL
   [`n:num`; `grid':A->bool`; `enc':(num->int)->num->A`]) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `KK:(V->num->A)->(num->V->int)->A` (LABEL_TAC "KK")) THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `k:A ring`] RH_MARGINAL_WITT_PACKING_TEICH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x u. (!l. l < n
               ==> x l IN cartesian_product As
                            (\a. ring_carrier(integer_mod_ring(q EXP e))) /\
                   u l IN cartesian_product As
                            (\a. ring_carrier(integer_mod_ring(q EXP e))))
          ==> (!i. i IN Is
                   ==> (enc:(num->int)->num->A)
                         (RESTRICTION {l | l < n} ((L:I->(V->int)->int) i o x)) IN
                       ring_carrier(rh_marginal_witt_packing_witt q e k) /\
                       enc (RESTRICTION {l | l < n} (L i o u)) IN
                       ring_carrier(rh_marginal_witt_packing_witt q e k)) /\
              (!j. j IN Js
                   ==> enc (RESTRICTION {l | l < n} ((M:J->(V->int)->int) j o x)) IN
                       ring_carrier(rh_marginal_witt_packing_witt q e k) /\
                       enc (RESTRICTION {l | l < n} (M j o u)) IN
                       ring_carrier(rh_marginal_witt_packing_witt q e k))`
  (LABEL_TAC "T") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[o_THM; RING_SUM]; ALL_TAC] THEN
  ABBREV_TAC
   `pt = \(t:A) (x:num->V->int) (u:num->V->int) (a:V).
           ring_add (rh_marginal_witt_packing_witt q e k)
             (rh_marginal_witt_packing_grid_vec n enc u a)
             (ring_mul (rh_marginal_witt_packing_witt q e k)
                (rh_marginal_witt_packing_teich q e k (ring_inv k t))
                (rh_marginal_witt_packing_grid_vec n enc x a))` THEN
  ABBREV_TAC
   `sl = \(u:num->A) (x:num->A) (z:num->A).
           rh_marginal_witt_packing_sel q e (poly_ring k (:1)) n
             (ring_sub (rh_marginal_witt_packing_witt q e (poly_ring k (:1)))
                (ring_add (rh_marginal_witt_packing_witt q e (poly_ring k (:1)))
                   (ring_mul (rh_marginal_witt_packing_witt q e (poly_ring k (:1)))
                      (rh_marginal_witt_packing_teich q e (poly_ring k (:1))
                         (poly_var k one))
                      (rh_marginal_witt_packing_map e (poly_const k) u))
                   (rh_marginal_witt_packing_map e (poly_const k) x))
                (rh_marginal_witt_packing_map e (poly_const k) z))` THEN
  EXISTS_TAC
   `\(t:A) (x:num->V->int) (y:num->V->int) (u:num->V->int).
      if y IN cartesian_product {i | i < n + c}
                (\i. cartesian_product As
                       (\j. ring_carrier (integer_mod_ring (q EXP e)))) /\
         (KK:(V->num->A)->(num->V->int)->A) (pt t x u) y IN ring_carrier k
      then KK (pt t x u) y else ring_0 k` THEN
  EXISTS_TAC
   `\(t:A) (lx:num->int) (ly:num->int) (ob:num->int).
      if !l. l < n ==> ob l IN ring_carrier (integer_mod_ring (q EXP e))
      then rh_marginal_witt_packing_sel q e k n
             (ring_sub (rh_marginal_witt_packing_witt q e k)
                ((enc':(num->int)->num->A) (RESTRICTION {i | i < n + c} ly))
                (ring_add (rh_marginal_witt_packing_witt q e k)
                   (ring_mul (rh_marginal_witt_packing_witt q e k)
                      (rh_marginal_witt_packing_teich q e k (ring_inv k t))
                      (enc (RESTRICTION {i | i < n} lx)))
                   (enc (RESTRICTION {i | i < n} ob))))
      else ring_0 k` THEN
  EXISTS_TAC
   `\(t:A) (my:num->int) (p:num->int).
      if !l. l < n ==> p l IN ring_carrier (integer_mod_ring (q EXP e))
      then rh_marginal_witt_packing_sel q e k n
             (ring_sub (rh_marginal_witt_packing_witt q e k)
                (ring_mul (rh_marginal_witt_packing_witt q e k)
                   (rh_marginal_witt_packing_teich q e k t)
                   ((enc':(num->int)->num->A) (RESTRICTION {i | i < n + c} my)))
                (enc (RESTRICTION {i | i < n} p)))
      else ring_0 k` THEN
  EXISTS_TAC
   `\(x:num->V->int) (u:num->V->int) (ob:I->num->int) (p:J->num->int).
      if (!i l. i IN Is /\ l < n
                ==> ob i l IN ring_carrier (integer_mod_ring (q EXP e))) /\
         (!j l. j IN Js /\ l < n
                ==> p j l IN ring_carrier (integer_mod_ring (q EXP e)))
      then ring_mul (poly_ring k (:1))
             (ring_product (poly_ring k (:1)) Is
                (\i. poly_const k
                       (rh_marginal_witt_packing_sel q e k n
                          (ring_sub (rh_marginal_witt_packing_witt q e k)
                             ((enc:(num->int)->num->A)
                                (RESTRICTION {l | l < n} ((L:I->(V->int)->int) i o u)))
                             (enc (RESTRICTION {l | l < n} (ob i)))))))
             (ring_product (poly_ring k (:1)) Js
                (\j. (sl:(num->A)->(num->A)->(num->A)->(1->num)->A)
                       (enc (RESTRICTION {l | l < n} ((M:J->(V->int)->int) j o u)))
                       (enc (RESTRICTION {l | l < n} (M j o x)))
                       (enc (RESTRICTION {l | l < n} (p j)))))
      else poly_0 k` THEN
  ASM_REWRITE_TAC[rh_marginal_kernel] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_INTEGER_MOD_RING;
                 EXP_EQ_0; PRIME_IMP_NZ];
    ASM_SMT_TAC[RING_0];
    ASM_SMT_TAC[RING_0; RH_MARGINAL_WITT_INTERP_SEL_IN];
    ASM_SMT_TAC[RING_0; RH_MARGINAL_WITT_INTERP_SEL_IN];
    ASM_SMT_TAC[RING_MUL; RING_PRODUCT; RING_0; POLY_RING_CLAUSES];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "T" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    COND_CASES_TAC THENL
     [POP_ASSUM STRIP_ASSUME_TAC;
      REWRITE_TAC[POLY_EVAL_0] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `y:num->V->int` THEN
      STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RH_MARGINAL_KERNELS_MUL3_ZERO THEN REWRITE_TAC[RING_PRODUCT] THEN
      CONJ_TAC THENL [COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[DE_MORGAN_THM; NOT_FORALL_THM; NOT_IMP] THEN
      DISCH_THEN(DISJ_CASES_THEN2
       (X_CHOOSE_THEN `i0:I` (X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `j0:J` (X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC))) THENL
       [DISJ1_TAC THEN MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i0:I` THEN
        ASM_SMT_TAC[];
        DISJ2_TAC THEN MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `j0:J` THEN
        ASM_SMT_TAC[]]] THEN
    SUBGOAL_THEN `ring_inv k t IN ring_carrier (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (rh_marginal_witt_packing_witt q e k)
        (rh_marginal_witt_packing_teich q e k t)
        (rh_marginal_witt_packing_teich q e k (ring_inv k t)) =
      ring_1 (rh_marginal_witt_packing_witt q e (k:A ring))`
    ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`; `t:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "sl" THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
      REWRITE_RULE[o_DEF] (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_PRODUCT th));
      RING_PRODUCT; POLY_CONST; POLY_EVAL_CONST;
      RH_MARGINAL_WITT_INTERP_SEL_IN]) THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "KK" (MP_TAC o SPEC
      `(pt:A->(num->V->int)->(num->V->int)->V->num->A) t x u`) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "pt" THEN
      MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]] THEN
      MATCH_MP_TAC RH_MARGINAL_KERNELS_VEC_IN THEN
      MAP_EVERY EXISTS_TAC [`grid:A->bool`; `As:V->bool`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL
     [`\ij:I+J. if (?i'. ij = INL i') then ring_1 (rh_marginal_witt_packing_witt q e k)
                else rh_marginal_witt_packing_teich q e (k:A ring) t`;
      `\ij:I+J. if (?i'. ij = INL i')
                then ring_add (rh_marginal_witt_packing_witt q e k)
                       (ring_mul (rh_marginal_witt_packing_witt q e k)
                          (rh_marginal_witt_packing_teich q e (k:A ring)
                             (ring_inv k t))
                          ((enc:(num->int)->num->A)
                             (RESTRICTION {l | l < n}
                                ((L:I->(V->int)->int) (OUTL ij) o x))))
                       (enc (RESTRICTION {l | l < n}
                               ((ob:I->num->int) (OUTL ij))))
                else enc (RESTRICTION {l | l < n} ((p:J->num->int) (OUTR ij)))`]))
    THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `ij:I+J` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RH_MARGINAL_KERNELS_SUM_TEST; OUTL; OUTR; RING_1; RING_ADD;
                   RING_MUL];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_MARGINAL_KERNELS_COMBINE2 THEN
    ASM_REWRITE_TAC[RH_MARGINAL_KERNELS_SUM_TEST; OUTL; OUTR] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:num->V->int` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`i:I`; `y:num->V->int`] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [IN_CARTESIAN_PRODUCT] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_SUM; INST
       [`(L:I->(V->int)->int) i`,`Lf:(V->int)->int`]
       (SPEC_ALL RH_MARGINAL_KERNELS_PACK)];
      MAP_EVERY X_GEN_TAC [`j:J`; `y:num->V->int`] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [IN_CARTESIAN_PRODUCT] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[INST [`(M:J->(V->int)->int) j`,`Lf:(V->int)->int`]
       (SPEC_ALL RH_MARGINAL_KERNELS_PACK)];
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN EXPAND_TAC "pt" THEN
      ASM_SIMP_TAC[INST [`(L:I->(V->int)->int) i`,`Lf:(V->int)->int`]
       (SPEC_ALL RH_MARGINAL_KERNELS_AT_POINT)] THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) u t x ob.
          u IN ring_carrier r /\ t IN ring_carrier r /\
          x IN ring_carrier r /\ ob IN ring_carrier r
          ==> ring_sub r u ob =
              ring_sub r (ring_mul r (ring_1 r) (ring_add r u (ring_mul r t x)))
                         (ring_add r (ring_mul r t x) ob)`) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `j:J` THEN DISCH_TAC THEN EXPAND_TAC "pt" THEN
      ASM_SIMP_TAC[RH_MARGINAL_KERNELS_EVAL_SLOPE;
       INST [`(M:J->(V->int)->int) j`,`Lf:(V->int)->int`]
       (SPEC_ALL RH_MARGINAL_KERNELS_AT_POINT)] THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) tt ti u x pp.
          tt IN ring_carrier r /\ ti IN ring_carrier r /\
          u IN ring_carrier r /\ x IN ring_carrier r /\ pp IN ring_carrier r /\
          ring_mul r tt ti = ring_1 r
          ==> ring_sub r (ring_add r (ring_mul r tt u) x) pp =
              ring_sub r (ring_mul r tt (ring_add r u (ring_mul r ti x))) pp`) THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["lc"; "mc"] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "T" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    COND_CASES_TAC THENL
     [POP_ASSUM STRIP_ASSUME_TAC;
      ASM_SMT_TAC[POLY_EVAL_0]] THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`; `ring_0 k:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
    REWRITE_TAC[RING_0] THEN EXPAND_TAC "sl" THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
      REWRITE_RULE[o_DEF] (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_PRODUCT th));
      RING_PRODUCT; POLY_CONST; POLY_EVAL_CONST;
      RH_MARGINAL_WITT_INTERP_SEL_IN]) THEN
    TRANS_TAC EQ_TRANS `ring_mul k (ring_product k Is (\i. if RESTRICTION {l | l < n}
      ((L:I->(V->int)->int) i o u) = RESTRICTION {l | l < n} ((ob:I->num->int) i) then
      ring_1 k else ring_0 (k:A ring))) (ring_product k Js (\j. if RESTRICTION {l | l < n}
      ((M:J->(V->int)->int) j o x) = RESTRICTION {l | l < n} ((p:J->num->int) j) then
      ring_1 k else ring_0 k))` THEN
    CONJ_TAC THENL
     [BINOP_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RH_MARGINAL_KERNELS_EVAL_SLOPE; RING_0; RING_MUL_LZERO;
        RING_ADD_LZERO; RH_MARGINAL_WITT_PACKING_SEL_SUB_ENC; PRODUCT_GROUP;
        RING_ADDITIVE_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM; o_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_MARGINAL_KERNELS_PRODUCT_BOOLE; RESTRICTION_EXTENSION; IN_ELIM_THM;
      o_THM] THEN
    ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1]]);;
