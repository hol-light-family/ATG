(* ========================================================================= *)
(* From finite prices to all placements. Rates lift to log prices            *)
(* (tr_schanuel_tensor_price_is_price) over any field extension that is not  *)
(* a number field; compatible lifts on the finite site sets glue to a        *)
(* global lift.                                                              *)
(*                                                                           *)
(*   rh_tensor_rate_price_lift k l sg u p q   the price q over l lifts p on  *)
(*                                            the objects on u               *)
(*   RH_TENSOR_RATE_PRICE_LIFT_D, _PRICE_LIFT_WIDTH, _LIFT_GLOBAL,           *)
(*   _LIFT_ZERO, _LIFT_SCALED, _PRICE_ID, _SCALED_LONE, _SCALED_LIFT,        *)
(*   _IS_RATES_LIFT, _RATES_BIG                                              *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_tensor_rate_basic.ml and               *)
(* Tensor/rh_tensor_rate_price_image.ml).                                    *)
(* - Fields are rings k:A ring, l:B ring (field k, field l hypotheses),      *)
(*   ring homomorphisms sg:A->B with ring_homomorphism (k,l) sg.             *)
(* - Site sets: rates on all sites of the type S are                         *)
(*   rh_tensor_rate_is_rates k (:S); on a finite site set s the values of p  *)
(*   are taken at the objects on s (rh_tensor_rate_objs k s). That s has at  *)
(*   most one site is: any two sites of s are equal.                         *)
(* - rh_tensor_rate_price_lift k l sg u p q: q is a log price over l (the    *)
(*   first conjunct of the definition) with                                  *)
(*   q (tr_schanuel_tensor_price_obj_base l sg x) = p x for all objects x    *)
(*   on the site set u (u = (:S) for all sites of the type S; a finite u     *)
(*   for prices on finite site sets).                                        *)
(* - RH_TENSOR_RATE_RATES_BIG: the extension field is stated with the field  *)
(*   type of RH_TENSOR_RATE_EXISTS_BIG (fractions of polynomials over k in   *)
(*   real-indexed variables).                                                *)
(* - RH_TENSOR_RATE_PRICE_ID: prices vanish to ARB off the objects, so the   *)
(*   conclusion is about the restriction of p to the objects.                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 37 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_price_image.ml";;
needs "Tensor/rh_tensor_rate_singleton.ml";;
needs "Tensor/rh_tensor_rate_basic.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lifts through field extensions.                                           *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_price_lift = new_definition
 `rh_tensor_rate_price_lift (k:A ring) (l:B ring) (sg:A->B) (u:S->bool)
                            (p:(S)layout#(idx->A)->real)
                            (q:(S)layout#(idx->B)->real) <=>
    tr_schanuel_tensor_price_is_price l q /\
    !x. x IN rh_tensor_rate_objs k u
        ==> q (tr_schanuel_tensor_price_obj_base l sg x) = p x`;;

let RH_TENSOR_RATE_BASE_CHANGE_OBJ_BASE_LABEL = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (J:C->bool) (g:C->S) X.
        ring_homomorphism (k,l) sg
        ==> tr_schanuel_tensor_price_obj_base l sg
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k J g X)) =
            tr_schanuel_tensor_price_raw_obj l
              (tr_schanuel_tensor_price_raw_label l J g X)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
              TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_LABEL]);;

let RH_TENSOR_RATE_BASE_CHANGE_OBJS_EDGE = prove
 (`!(k:A ring) (u:S->bool) a b X.
        FINITE X /\ a IN u /\ b IN u
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_edge k a b X) IN
            rh_tensor_rate_objs k u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_raw_edge] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_RAW; tr_tensor_wire; RING_0; RING_1; tr_tensor_layout_wire;
    TR_TENSOR_LAYOUT_SUPP_PROD; TR_TENSOR_LAYOUT_SUPP_ATOM]);;

let RH_TENSOR_RATE_BASE_CHANGE_OBJS_LABEL = prove
 (`!(k:A ring) (u:S->bool) (J:C->bool) (g:C->S) X.
        FINITE J /\ FINITE X /\ IMAGE g J SUBSET u
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_label k J g X) IN
            rh_tensor_rate_objs k u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_raw_label] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_OBJS_RAW THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_shared; RING_0; RING_1];
    REWRITE_TAC[tr_tensor_layout_shared] THEN
    TRANS_TAC SUBSET_TRANS `UNIONS {tr_tensor_layout_supp (tr_tensor_layout_atom ((g:C->S) i) X) | i
      IN J}` THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUPP_PI; UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    TRANS_TAC SUBSET_TRANS `{(g:C->S) i}` THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUPP_ATOM] THEN ASM SET_TAC[]]);;

let RH_TENSOR_RATE_PRICE_LIFT_D = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (u:S->bool) p q a b.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        rh_tensor_rate_price_lift k l sg u p q /\ a IN u /\ b IN u
        ==> tr_schanuel_tensor_price_price_d l q a b =
            rh_tensor_rate_rates_d k p a b`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_price_d; rh_tensor_rate_rates_d] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
    TR_SCHANUEL_TENSOR_PRICE_MASK_EDGE_BASE th)]) THEN
  ASM_SMT_TAC[rh_tensor_rate_price_lift; RH_TENSOR_RATE_BASE_CHANGE_OBJS_EDGE;
    TR_BASIC_FINITE_IXNUMS]);;

let RH_TENSOR_RATE_PRICE_LIFT_WIDTH = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (u:S->bool) p q (J:C->bool) (g:C->S).
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        rh_tensor_rate_price_lift k l sg u p q /\
        FINITE J /\ IMAGE g J SUBSET u
        ==> tr_schanuel_tensor_price_price_width l q J g =
            rh_tensor_rate_rates_width k p J g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_price_width; rh_tensor_rate_rates_width] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
    RH_TENSOR_RATE_BASE_CHANGE_OBJ_BASE_LABEL th)]) THEN
  ASM_SMT_TAC[rh_tensor_rate_price_lift; RH_TENSOR_RATE_BASE_CHANGE_OBJS_LABEL;
    TR_BASIC_FINITE_IXNUMS]);;

let RH_TENSOR_RATE_BASE_CHANGE_CLOSED_EVAL = prove
 (`!(top:(C->real)topology) (P:B->bool) (y:B->C) (c:B->real).
        (!i. P i ==> continuous_map (top,euclideanreal) (\q. q (y i)))
        ==> closed_in top {q | q IN topspace top /\ !i. P i ==> q (y i) = c i}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?i:B. P i` THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[SET_RULE `{x | x IN (s:D->bool)} = s`; CLOSED_IN_TOPSPACE]] THEN
  SUBGOAL_THEN
   `{q | q IN topspace top /\ !i. P i ==> q ((y:B->C) i) = (c:B->real) i} =
    INTERS {{q | q IN topspace top /\ (\q:C->real. q (y i)) q IN {c i}} | P i}`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTERS_GSPEC; IN_SING; EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC CLOSED_IN_INTERS THEN
    REWRITE_TAC[FORALL_IN_GSPEC; SET_RULE `{(f:D->E->bool) x | (P:D->bool) x} = {} <=> !x. ~P x`] THEN
    ASM_SMT_TAC[CLOSED_IN_CONTINUOUS_MAP_PREIMAGE; REAL_CLOSED_IN; REAL_CLOSED_SING]]);;

let RH_TENSOR_RATE_LIFT_GLOBAL = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (p:(S)layout#(idx->A)->real).
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        (!s. FINITE s ==> ?q. rh_tensor_rate_price_lift k l sg s p q)
        ==> ?q. rh_tensor_rate_price_lift k l sg (:S) p q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `rh_tensor_rate_rates_d (k:A ring) (p:(S)layout#(idx->A)->real)`;
    `\s:S->bool. {q | q IN topspace (tr_schanuel_tensor_price_price_topology (l:B ring)) /\
                      !x. x IN rh_tensor_rate_objs (k:A ring) s
                          ==> q (tr_schanuel_tensor_price_obj_base l (sg:A->B) x) =
                              (p:(S)layout#(idx->A)->real) x}`]
   TR_SCHANUEL_TENSOR_PRICE_GLUE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_TENSOR_RATE_BASE_CHANGE_CLOSED_EVAL;
        TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL];
      REWRITE_TAC[rh_tensor_rate_objs] THEN SET_TAC[];
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
        TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; rh_tensor_rate_price_lift;
        RH_TENSOR_RATE_PRICE_LIFT_D]];
    DISCH_THEN(X_CHOOSE_THEN `q:(S)layout#(idx->B)->real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:(S)layout#(idx->B)->real` THEN
    ASM_REWRITE_TAC[rh_tensor_rate_price_lift; GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC] THEN
    X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `tr_schanuel_tensor_price_obj_supp (k:A ring)
                                   (x:(S)layout#(idx->A))`) THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `x IN rh_tensor_rate_objs (k:A ring) (:S)` THEN
    REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM; SUBSET_REFL; SUBSET_UNIV]]);;

let RH_TENSOR_RATE_LIFT_ZERO = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (u:S->bool) p.
        field l /\ ring_homomorphism (k,l) sg /\
        (!x. x IN rh_tensor_rate_objs k u ==> p x = &0)
        ==> ?q. rh_tensor_rate_price_lift k l sg u p q`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `tr_schanuel_tensor_price_zero_price (l:B ring):(S)layout#(idx->B)->real` THEN
  ASM_SIMP_TAC[rh_tensor_rate_price_lift; TR_SCHANUEL_TENSOR_PRICE_ZERO_PRICE;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_ZERO_APPLY; TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN;
    rh_tensor_rate_objs; IN_ELIM_THM]);;

let RH_TENSOR_RATE_LIFT_SCALED = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) ph a p q.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        rh_tensor_rate_is_point k s ph /\ &0 <= a /\
        (!x. x IN rh_tensor_rate_objs k s
             ==> p x = a * rh_tensor_rate_logb2 (ph x)) /\
        tr_schanuel_tensor_price_is_price l q /\
        (!x. x IN rh_tensor_rate_objs k s
             ==> tr_schanuel_tensor_price_price_rho l q
                   (tr_schanuel_tensor_price_obj_base l sg x) = ph x)
        ==> ?r. rh_tensor_rate_price_lift k l sg s p r`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `tr_schanuel_tensor_price_price_scale (l:B ring)
                (q:(S)layout#(idx->B)->real) a` THEN
  ASM_SIMP_TAC[rh_tensor_rate_price_lift; TR_SCHANUEL_TENSOR_PRICE_PRICE_SCALE] THEN
  X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B) (x:(S)layout#(idx->A)) IN
                tr_schanuel_tensor_price_obj l` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `x IN rh_tensor_rate_objs (k:A ring) (s:S->bool)` THEN
    SIMP_TAC[rh_tensor_rate_objs; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY; RH_TENSOR_RATE_FULL_LOG]);;

let RH_TENSOR_RATE_PRICE_ID = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        field k /\ (?q. rh_tensor_rate_price_lift k k (\a. a) (:S) p q)
        ==> tr_schanuel_tensor_price_is_price k
              (RESTRICTION (tr_schanuel_tensor_price_obj k) p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `q:(S)layout#(idx->A)->real` MP_TAC)) THEN
  REWRITE_TAC[rh_tensor_rate_price_lift; RH_TENSOR_RATE_OBJS_UNIV] THEN STRIP_TAC THEN
  SUBGOAL_THEN `RESTRICTION (tr_schanuel_tensor_price_obj k)
                  (p:(S)layout#(idx->A)->real) = q`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[tr_schanuel_tensor_price_is_price]) THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; EXTENSIONAL; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_BASE_ID]);;

(* ------------------------------------------------------------------------- *)
(* Scaled prices and rates.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_BASE_CHANGE_POINT_LONE = prove
 (`!(k:A ring) (s:S->bool) ph x.
        field k /\ (!a b. a IN s /\ b IN s ==> a = b) /\
        rh_tensor_rate_is_point k s ph /\ x IN rh_tensor_rate_objs k s
        ==> rh_tensor_rate_logb2 (ph x) = &0`,
  ASM_SMT_TAC[rh_tensor_rate_is_point; rh_tensor_rate_logb2; LIB_RLOG_0;
    RH_TENSOR_RATE_OBJS_CLAUSES; RH_TENSOR_RATE_RES_LONE; LIB_RLOG_1]);;

let RH_TENSOR_RATE_SCALED_LONE = prove
 (`!(k:A ring) (s:S->bool) p.
        field k /\ (!a b. a IN s /\ b IN s ==> a = b)
        ==> (rh_tensor_rate_scaled k s p <=>
             !x. x IN rh_tensor_rate_objs k s ==> p x = &0)`,
  ASM_SMT_TAC[rh_tensor_rate_scaled; RH_TENSOR_RATE_BASE_CHANGE_POINT_LONE]);;

let RH_TENSOR_RATE_SCALED_LIFT = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) p.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\ ~number_field l /\
        FINITE s /\ rh_tensor_rate_scaled k s p
        ==> ?q. rh_tensor_rate_price_lift k l sg s p q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:S->bool = {}` THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_LIFT_ZERO; RH_TENSOR_RATE_SCALED_LONE]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[rh_tensor_rate_scaled]) THENL
   [MATCH_MP_TAC RH_TENSOR_RATE_LIFT_ZERO THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RH_TENSOR_RATE_FULL_PRICED_NF; RH_TENSOR_RATE_LIFT_SCALED]]);;

let RH_TENSOR_RATE_IS_RATES_LIFT = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (p:(S)layout#(idx->A)->real).
        field k /\ field l /\ ring_homomorphism (k,l) sg /\ ~number_field l /\
        rh_tensor_rate_is_rates k (:S) p
        ==> ?q. rh_tensor_rate_price_lift k l sg (:S) p q`,
  ASM_SMT_TAC[RH_TENSOR_RATE_LIFT_GLOBAL; RH_TENSOR_RATE_SCALED_LIFT; rh_tensor_rate_is_rates;
    SUBSET_UNIV]);;

let RH_TENSOR_RATE_RATES_BIG = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        field k /\ rh_tensor_rate_is_rates k (:S) p
        ==> ?(l:(((real->num)->A)#((real->num)->A)->bool) ring)
             (sg:A->(((real->num)->A)#((real->num)->A)->bool)) q.
              field l /\ ring_homomorphism (k,l) sg /\
              ~number_field l /\ INFINITE (ring_carrier l) /\
              rh_tensor_rate_price_lift k l sg (:S) p q`,
  ASM_SMT_TAC[RH_TENSOR_RATE_EXISTS_BIG; RH_TENSOR_RATE_IS_RATES_LIFT]);;
