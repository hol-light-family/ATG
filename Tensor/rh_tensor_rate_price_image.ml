(* ========================================================================= *)
(* Base change of objects along field homomorphisms, the pullback of         *)
(* spectral points, a field with an injection of the reals is not a number   *)
(* field, every field has an infinite extension which is not a number field, *)
(* and on finite site sets the compact slice of the prices of width one      *)
(* separates and realizes spectral points: two-object comparison and points  *)
(* as spectral parts of prices over non number fields.                       *)
(*                                                                           *)
(*   RH_TENSOR_RATE_BASE_ID, _BASE_NE                                        *)
(*                                        base change of objects             *)
(*   rh_tensor_rate_point_base l sg ph    the pullback of the point ph       *)
(*   RH_TENSOR_RATE_POINT_BASE            the pullback is a point            *)
(*   RH_TENSOR_RATE_NOT_NF_REAL_CARD      an injection of the reals          *)
(*   RH_TENSOR_RATE_EXISTS_BIG            the infinite extension             *)
(*   RH_TENSOR_RATE_FULL_EXCHANGE         two-object comparison              *)
(*   RH_TENSOR_RATE_FULL_PRICED, _FULL_PRICED_NF                             *)
(*                                        points as spectral parts of prices *)
(*                                                                           *)
(* Encoding (as in Tensor/rh_tensor_rate_basic.ml and                        *)
(* Tensor/tr_schanuel_tensor_price_basic.ml).                                *)
(* - The fields are rings k:A ring, l:B ring with field k etc. as            *)
(*   hypotheses; the homomorphisms are sg:A->B with                          *)
(*   ring_homomorphism (k,l) sg; the identity is (\a. a). The base change of *)
(*   the object x along sg is tr_schanuel_tensor_price_obj_base l sg x.      *)
(* - The sites are a finite set s:S->bool (FINITE s, and ~(s = {}) for a     *)
(*   nonempty set): the objects on s are rh_tensor_rate_objs k s, the points *)
(*   on s are the functions ph with rh_tensor_rate_is_point k s ph, the      *)
(*   prices are prices on the ambient site type                              *)
(*   (tr_schanuel_tensor_price_is_price) and the width of p on s is          *)
(*   tr_schanuel_tensor_price_price_width l p s (\a. a).                     *)
(* - rh_tensor_rate_point_base l sg ph is the function                       *)
(*   \x. ph (tr_schanuel_tensor_price_obj_base l sg x), with the validity    *)
(*   theorem RH_TENSOR_RATE_POINT_BASE.                                      *)
(* - RH_TENSOR_RATE_NOT_NF_REAL_CARD: the injection is f:real->B with values *)
(*   in the carrier of l, injective.                                         *)
(* - RH_TENSOR_RATE_EXISTS_BIG: the extension is stated for the fixed type   *)
(*   of the field of fractions of the polynomials over k in variables        *)
(*   indexed by the reals, the type                                          *)
(*   (((real->num)->A)#((real->num)->A)->bool) of                            *)
(*   fraction_ring (poly_ring k (:real)); that it is infinite is             *)
(*   INFINITE (ring_carrier l).                                              *)
(* - RH_TENSOR_RATE_FULL_EXCHANGE: x, y are nonzero objects on the finite    *)
(*   site set s; the hypothesis quantifies over the prices p of width one on *)
(*   s; the conclusion is                                                    *)
(*   tr_schanuel_tensor_price_asymptotic_order k {x} {y} over the ambient    *)
(*   site type (the objects are supported in s).                             *)
(* - RH_TENSOR_RATE_FULL_PRICED, _FULL_PRICED_NF: the conclusions hold for   *)
(*   the objects on s.                                                       *)
(* - The proof of RH_TENSOR_RATE_FULL_PRICED needs the compactness of the    *)
(*   width-one slice. The prices live on the ambient site type, so it uses   *)
(*   the compact set of width-one prices whose edge prices are at most 1     *)
(*   (TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT): the pullback of a width-one   *)
(*   price along a retraction onto s lies in it and agrees with the price on *)
(*   the objects on s.                                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_basic.ml";;
needs "Tensor/rh_tensor_rate_full_width.ml";;
needs "Tensor/rh_tensor_rate_log_approx.ml";;
needs "Tensor/rh_tensor_rate_powers.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Base change of objects.                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_BASE_ID = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_base k (\a. a) x = x`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_base; tr_schanuel_tensor_price_raw_base; ETA_AX;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]);;

let RH_TENSOR_RATE_BASE_NE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (x:(S)layout#(idx->A)).
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        x IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> ~(tr_schanuel_tensor_price_obj_base l sg x =
              tr_schanuel_tensor_price_obj_zero l)`,
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_EQ_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Pullback of spectral points.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_PRICE_IMAGE_SUPP_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (x:(S)layout#(idx->A)).
        ring_homomorphism (k,l) sg /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_supp l
              (tr_schanuel_tensor_price_obj_base l sg x) SUBSET
            tr_schanuel_tensor_price_obj_supp k x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_ZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_ZERO;
    tr_schanuel_tensor_price_obj_base;
    tr_schanuel_tensor_price_raw_base;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]);;

let RH_TENSOR_RATE_PRICE_IMAGE_OBJS_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) x.
        ring_homomorphism (k,l) sg /\ x IN rh_tensor_rate_objs k s
        ==> tr_schanuel_tensor_price_obj_base l sg x IN rh_tensor_rate_objs l s`,
  REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN];
    ASM_MESON_TAC[RH_TENSOR_RATE_PRICE_IMAGE_SUPP_BASE; SUBSET_TRANS]]);;

let rh_tensor_rate_point_base = new_definition
 `rh_tensor_rate_point_base (l:B ring) (sg:A->B)
                            (ph:(S)layout#(idx->B)->real) =
    \x:(S)layout#(idx->A). ph (tr_schanuel_tensor_price_obj_base l sg x)`;;

let RH_TENSOR_RATE_POINT_BASE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) ph.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        rh_tensor_rate_is_point l s ph
        ==> rh_tensor_rate_is_point k s (rh_tensor_rate_point_base l sg ph)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_tensor_rate_is_point; rh_tensor_rate_point_base] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_ZERO;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_ONE] THEN
  SUBGOAL_THEN `!x. x IN rh_tensor_rate_objs (k:A ring) s
                    ==> tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B)
                          (x:(S)layout#(idx->A)) IN rh_tensor_rate_objs l s /\
                        x IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_PRICE_IMAGE_OBJS_BASE; RH_TENSOR_RATE_OBJS_OBJ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_BASE];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_MUL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!ff. (!x. x IN tr_tensor_layout_fmt L ==> ff x IN ring_carrier k)
         ==> tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B)
               (tr_schanuel_tensor_price_raw_obj k (L:(S)layout,ff)) =
             tr_schanuel_tensor_price_raw_obj l (L,\x. sg (ff x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`; `(L:(S)layout),(ff:idx->A)`]
      TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ) THEN
    ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw; tr_schanuel_tensor_price_raw_base] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
                           rand o lhand o snd)) THEN
  ANTS_TAC THENL [SIMP_TAC[RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj (l:B ring)
      (L:(S)layout,\x. (sg:A->B) (ring_sum k J (\j. (t:idx->idx->A) j x))) =
    tr_schanuel_tensor_price_raw_obj l (L,\x. ring_sum l J (\j. sg (t j x)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR; RING_HOMOMORPHISM_SUM; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum J (\j. (ph:(S)layout#(idx->B)->real)
                 (tr_schanuel_tensor_price_obj_base (l:B ring) (sg:A->B)
                   (tr_schanuel_tensor_price_raw_obj k
                      (L:(S)layout,(t:idx->idx->A) j)))) =
    sum J (\j. ph (tr_schanuel_tensor_price_raw_obj l (L,\x. sg (t j x))))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_EQ]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`J:idx->bool`; `L:(S)layout`; `\j x. (sg:A->B) ((t:idx->idx->A) j x)`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ring_homomorphism (k,l) (sg:A->B)` THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_tensor_rate_reads; RING_HOMOMORPHISM_0]);;

(* ------------------------------------------------------------------------- *)
(* Fields which are not number fields.                                       *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_PRICE_IMAGE_COUNTABLE_FOF = prove
 (`!r k (h:A->B).
        field_of_fractions (r,k) h /\ COUNTABLE(ring_carrier r)
        ==> COUNTABLE(ring_carrier k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  MATCH_MP_TAC COUNTABLE_SUBSET THEN
  EXISTS_TAC `IMAGE (\(a,b). ring_mul k (ring_inv k ((h:A->B) b)) (h a))
                    (ring_carrier r CROSS ring_carrier r)` THEN
  ASM_SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_CROSS; SUBSET; IN_IMAGE; EXISTS_PAIR_THM;
    IN_CROSS] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) b IN ring_carrier k /\ ~(h b = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(r,k) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN ASM SET_TAC[];
      ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID]);;

let RH_TENSOR_RATE_PRICE_IMAGE_NF_COUNTABLE = prove
 (`!k:A ring. number_field k ==> COUNTABLE(ring_carrier k)`,
  ASM_SMT_TAC[RH_TENSOR_RATE_PRICE_IMAGE_COUNTABLE_FOF; RING_OF_INTEGERS_FRACTION_FIELD;
    COUNTABLE_RING_OF_INTEGERS]);;

let RH_TENSOR_RATE_NOT_NF_REAL_CARD = prove
 (`!(l:B ring) (f:real->B).
        (!x. f x IN ring_carrier l) /\
        (!x y. f x = f y ==> x = y)
        ==> ~number_field l`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_TENSOR_RATE_PRICE_IMAGE_NF_COUNTABLE) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `COUNTABLE (IMAGE (f:real->B) (:real))` MP_TAC THENL
   [MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC `ring_carrier (l:B ring)` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SMT_TAC[COUNTABLE_IMAGE_INJ_EQ; UNCOUNTABLE_REAL]);;

let RH_TENSOR_RATE_EXISTS_BIG = prove
 (`!k:A ring.
        field k
        ==> ?(l:(((real->num)->A)#((real->num)->A)->bool) ring)
             (sg:A->(((real->num)->A)#((real->num)->A)->bool)).
              field l /\ ring_homomorphism (k,l) sg /\
              ~number_field l /\ INFINITE (ring_carrier l)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `R = poly_ring (k:A ring) (:real)` THEN
  ABBREV_TAC `fr = ring_fractionate (R:((real->num)->A) ring)
                     {a | ring_regular R a}` THEN
  SUBGOAL_THEN `integral_domain (R:((real->num)->A) ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `field_of_fractions (R:((real->num)->A) ring,fraction_ring R)
                  (fr:((real->num)->A)->((real->num)->A)#((real->num)->A)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fr" THEN ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  EXISTS_TAC `fraction_ring (R:((real->num)->A) ring)` THEN
  EXISTS_TAC `(fr:((real->num)->A)->((real->num)->A)#((real->num)->A)->bool) o
              poly_const (k:A ring)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `R:((real->num)->A) ring` THEN ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:real. (fr:((real->num)->A)->((real->num)->A)#((real->num)->A)->bool)
                (poly_var k x) IN ring_carrier (fraction_ring R)) /\
    (!x y:real. fr (poly_var k x) = fr (poly_var k y) ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!x:real. poly_var (k:A ring) x IN ring_carrier R`
    ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[POLY_VAR_UNIV]; ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (R,fraction_ring R)
        (fr:((real->num)->A)->((real->num)->A)#((real->num)->A)->bool)` THEN
      ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ASM_SMT_TAC[ring_monomorphism; poly_var; MONOMIAL_VAR_EQ; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_TENSOR_RATE_NOT_NF_REAL_CARD THEN
    EXISTS_TAC `\x:real. (fr:((real->num)->A)->((real->num)->A)#((real->num)->A)->bool)
                          (poly_var (k:A ring) x)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC `IMAGE (\x:real. (fr:((real->num)->A)->((real->num)->A)#((real->num)->A)->bool)
                               (poly_var (k:A ring) x)) (:real)` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[INFINITE_IMAGE; real_INFINITE]);;

(* ------------------------------------------------------------------------- *)
(* The compact slice of width one on finite site sets.                       *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_FULL_EXCHANGE = prove
 (`!(k:A ring) (s:S->bool) (x:(S)layout#(idx->A)) y.
        field k /\ FINITE s /\
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        (!p. tr_schanuel_tensor_price_is_price k p /\
             tr_schanuel_tensor_price_price_width k p s (\a. a) = &1
             ==> tr_schanuel_tensor_price_price_rho k p x <=
                 tr_schanuel_tensor_price_price_rho k p y)
        ==> tr_schanuel_tensor_price_asymptotic_order k {x} {y}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_PRICES THEN
  ASM_SIMP_TAC[SING_SUBSET; FINITE_SING; IN_SING;
                  tr_schanuel_tensor_price_live; UNWIND_THM2; RH_TENSOR_RATE_OBJS_OBJ] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG; RH_TENSOR_RATE_FULL_COLLAPSED;
    RH_TENSOR_RATE_FULL_NORM_WIDTH;
    RH_TENSOR_RATE_FULL_NORMALIZED_PRICE; TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF;
    RPOW_MONO_LE_EQ; RH_TENSOR_RATE_FULL_NORM_UN; REAL_LE_LMUL; RH_TENSOR_RATE_OBJS_OBJ]);;

let RH_TENSOR_RATE_PRICE_IMAGE_WIDTH_CONGR = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (J:B->bool) (f:B->S) g.
     (!i. i IN J ==> f i = g i)
     ==> tr_schanuel_tensor_price_price_width k p J f =
         tr_schanuel_tensor_price_price_width k p J g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_price_width;
              tr_schanuel_tensor_price_raw_label;
              tr_tensor_layout_shared; tr_tensor_layout_pi] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC TR_BASIC_IXPI_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let RH_TENSOR_RATE_PRICE_IMAGE_RHO_CONT = prove
 (`!(l:B ring) (top:((S)layout#(idx->B)->real)topology) y.
     continuous_map (top,euclideanreal) (\q. q y)
     ==> continuous_map (top,euclideanreal)
           (\q. tr_schanuel_tensor_price_price_rho l q y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_rho] THEN
  ASM_CASES_TAC `y = tr_schanuel_tensor_price_obj_zero (l:B ring):(S)layout#(idx->B)` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV; rpow;
    REAL_ARITH `&0 < &2`] THEN
  SUBGOAL_THEN `(\q:(S)layout#(idx->B)->real. exp(q y * log(&2))) =
                exp o (\q. q y * log(&2))` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_REAL_RMUL;
    REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP; SUBTOPOLOGY_UNIV; REAL_CONTINUOUS_ON_EXP]);;

let RH_TENSOR_RATE_FULL_PRICED = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) ph.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\
        FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph /\
        (!x y. x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
               ~(x = tr_schanuel_tensor_price_obj_zero k) /\
               ~(y = tr_schanuel_tensor_price_obj_zero k) /\
               tr_schanuel_tensor_price_asymptotic_order l
                 {tr_schanuel_tensor_price_obj_base l sg x}
                 {tr_schanuel_tensor_price_obj_base l sg y}
               ==> ph x <= ph y)
        ==> ?p. tr_schanuel_tensor_price_is_price l p /\
                tr_schanuel_tensor_price_price_width l p s (\a. a) = &1 /\
                !x. x IN rh_tensor_rate_objs k s
                    ==> tr_schanuel_tensor_price_price_rho l p
                          (tr_schanuel_tensor_price_obj_base l sg x) = ph x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?a0:S. a0 IN s` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  ABBREV_TAC `r = \a:S. if a IN s then a else a0` THEN
  SUBGOAL_THEN `(!a:S. r a IN s) /\ (!a:S. a IN s ==> r a = a)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "r" THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `E = {q:(S)layout#(idx->B)->real |
           q IN tr_schanuel_tensor_price_price l /\
           (!a b. tr_schanuel_tensor_price_price_d l q a b <= (\a:S b:S. &1) a b)} INTER
        {q | q IN topspace (tr_schanuel_tensor_price_price_topology l) /\
             (\q:(S)layout#(idx->B)->real.
                 tr_schanuel_tensor_price_price_width l q s (\a. a)) q IN {&1}}` THEN
  SUBGOAL_THEN `compact_in (tr_schanuel_tensor_price_price_topology (l:B ring))
                  (E:((S)layout#(idx->B)->real)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT] THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_SING] THEN
    REWRITE_TAC[tr_schanuel_tensor_price_price_width;
                TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN E <=>
        tr_schanuel_tensor_price_is_price (l:B ring)
          (q:(S)layout#(idx->B)->real) /\
        (!a b. tr_schanuel_tensor_price_price_d l q a b <= &1) /\
        tr_schanuel_tensor_price_price_width l q s (\a. a) = &1`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
                IN_SING] THEN
    REWRITE_TAC[tr_schanuel_tensor_price_price; IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = \q:(S)layout#(idx->B)->real.
          RESTRICTION (rh_tensor_rate_objs (k:A ring) s)
            (\x:(S)layout#(idx->A).
               tr_schanuel_tensor_price_price_rho (l:B ring) q
                 (tr_schanuel_tensor_price_obj_base l (sg:A->B) x))` THEN
  SUBGOAL_THEN
   `continuous_map
      (subtopology (tr_schanuel_tensor_price_price_topology (l:B ring)) E,
       rh_tensor_rate_point_topology (k:A ring) s)
      (f:((S)layout#(idx->B)->real)->(S)layout#(idx->A)->real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_TENSOR_RATE_POINT_CONTINUOUS_OF THEN CONJ_TAC THENL
     [X_GEN_TAC `q:(S)layout#(idx->B)->real` THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN STRIP_TAC THEN
      EXPAND_TAC "f" THEN
      ASM_SMT_TAC[RH_TENSOR_RATE_POINT_TOPSPACE; RH_TENSOR_RATE_IS_POINT_RESTRICTION;
                  RESTRICTION_IDEMP; RH_TENSOR_RATE_POINT_BASE; rh_tensor_rate_point_base;
                  RH_TENSOR_RATE_FULL_IS_POINT];
      X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
      EXPAND_TAC "f" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; RH_TENSOR_RATE_PRICE_IMAGE_RHO_CONT;
                  TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `closed_in (rh_tensor_rate_point_topology (k:A ring) s)
      (IMAGE (f:((S)layout#(idx->B)->real)->(S)layout#(idx->A)->real) E)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
    REWRITE_TAC[RH_TENSOR_RATE_POINT_HAUSDORFF] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology (tr_schanuel_tensor_price_price_topology (l:B ring))
                  (E:((S)layout#(idx->B)->real)->bool)` THEN
    ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p z. tr_schanuel_tensor_price_is_price (l:B ring) p /\
          z IN rh_tensor_rate_objs l (s:S->bool)
          ==> tr_schanuel_tensor_price_price_rho l
                (tr_schanuel_tensor_price_price_pull l p (r:S->S)) z =
              tr_schanuel_tensor_price_price_rho l p z`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN
   ASM_SMT_TAC[tr_schanuel_tensor_price_price_rho; TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
     TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_FIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. tr_schanuel_tensor_price_is_price (l:B ring) p /\
        tr_schanuel_tensor_price_price_width l p s (\a:S. a) = &1
        ==> tr_schanuel_tensor_price_price_pull l p (r:S->S) IN E`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_PULL] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `p:(S)layout#(idx->B)->real`; `s:S->bool`;
                     `\a:S. a`; `(r:S->S) a`; `(r:S->S) b`]
        TR_SCHANUEL_TENSOR_PRICE_PRICE_D_WIDTH) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RH_TENSOR_RATE_PRICE_IMAGE_WIDTH_CONGR]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`;
                 `RESTRICTION (rh_tensor_rate_objs (k:A ring) s)
                    (ph:(S)layout#(idx->A)->real)`;
                 `IMAGE (f:((S)layout#(idx->B)->real)->(S)layout#(idx->A)->real) E`]
    RH_TENSOR_RATE_LOG_APPROX_DETECT) THEN
  ASM_REWRITE_TAC[RH_TENSOR_RATE_POINT_TOPSPACE;
                  RH_TENSOR_RATE_IS_POINT_RESTRICTION; RESTRICTION_IDEMP] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:(S)layout#(idx->A)`; `y:(S)layout#(idx->A)`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) =
        "tr_schanuel_tensor_price_asymptotic_order" with Failure _ -> false))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
                  (y:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_OBJ]; ALL_TAC] THEN
    MATCH_MP_TAC RH_TENSOR_RATE_FULL_EXCHANGE THEN EXISTS_TAC `s:S->bool` THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_PRICE_IMAGE_OBJS_BASE; RH_TENSOR_RATE_BASE_NE] THEN
    X_GEN_TAC `p:(S)layout#(idx->B)->real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `(f:((S)layout#(idx->B)->real)->(S)layout#(idx->A)->real)
         (tr_schanuel_tensor_price_price_pull (l:B ring) p (r:S->S))`) THEN
    ANTS_TAC THENL [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "f" THEN ASM_SMT_TAC[RESTRICTION; RH_TENSOR_RATE_PRICE_IMAGE_OBJS_BASE];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(S)layout#(idx->B)->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:(S)layout#(idx->B)->real` THEN
  UNDISCH_TAC `(q:(S)layout#(idx->B)->real) IN E` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `x:(S)layout#(idx->A)` o check (fun th ->
    try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "RESTRICTION"
    with Failure _ -> false)) THEN
  EXPAND_TAC "f" THEN ASM_REWRITE_TAC[RESTRICTION] THEN MESON_TAC[]);;

let RH_TENSOR_RATE_FULL_PRICED_NF = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) ph.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\ ~number_field l /\
        FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph
        ==> ?p. tr_schanuel_tensor_price_is_price l p /\
                tr_schanuel_tensor_price_price_width l p s (\a. a) = &1 /\
                !x. x IN rh_tensor_rate_objs k s
                    ==> tr_schanuel_tensor_price_price_rho l p
                          (tr_schanuel_tensor_price_obj_base l sg x) = ph x`,
  ASM_SMT_TAC[RH_TENSOR_RATE_FULL_PRICED; RH_TENSOR_RATE_POWER_COMPARISON_COMPARE]);;
