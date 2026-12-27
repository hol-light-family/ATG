(* ========================================================================= *)
(* Graded arrays (a label view, row and tap sites, an additive score on      *)
(* degree tuples, coefficients at labels and degrees), their sectors (n      *)
(* copies with prescribed total degree), the degree and sector views, the    *)
(* sector cost and rate, and the pressure (sup of the rates).                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A graded array is an element of the record type (A)rh_graded with      *)
(*    constructor RhGraded label x row i tap score coeff and the accessors   *)
(*    rh_graded_label, rh_graded_x (rows), rh_graded_row, rh_graded_i        *)
(*    (taps), rh_graded_tap, rh_graded_score, rh_graded_coeff. As for Bose   *)
(*    systems, labels are the carrier rh_graded_l a of the label view (a set *)
(*    of idx) and the rows and taps are sets of idx.                         *)
(*  - The degree tuples are the set rh_graded_degs Xs Is of the pairs d of   *)
(*    type (idx->num)#(idx->num) with FST d vanishing off the rows and SND d *)
(*    off the taps (of finite support when Xs, Is are finite), with the      *)
(*    addition rh_graded_deg_add (RH/rh_pressure_sector_word.ml) and the     *)
(*    zero rh_graded_deg_zero.                                               *)
(*  - The typing of a graded array (coefficients in the carrier of k, the    *)
(*    score additive) and the finiteness of labels, rows and taps form the   *)
(*    predicate rh_graded k a.                                               *)
(*  - Views are on idx (Tensor/rh_price_view_defs.ml), so degrees and words  *)
(*    are coded: rh_graded_deg_code Xs Is d = ixpair (ixfun Xs (Ixn o FST    *)
(*    d)) (ixfun Is (Ixn o SND d)) with the inverse rh_graded_deg_decode; a  *)
(*    word w (RH/rh_pressure_sector_word.ml) is coded letterwise by          *)
(*    rh_graded_word_code (an element of the n-th power of the degree        *)
(*    codes). The sector indices (n labels and the code of a word) form the  *)
(*    format rh_graded_indices Ls Xs Is n d. For an array a,                 *)
(*    rh_graded_degrees a, rh_graded_code a and rh_graded_decode a are the   *)
(*    degree set and the codings for its rows and taps.                      *)
(*  - The degree view is rh_graded_degree_view a, the product of the two pi  *)
(*    views of atoms on the codes Ixn n, over the rows and over the taps;    *)
(*    its relation on degrees is rh_graded_deg_rel a                         *)
(*    (RH_GRADED_DEGREE_VIEW_REL).                                           *)
(*  - The sector is rh_graded_sector k a n d, a function on the codes        *)
(*    (ring_product over i < n; it does not depend on d, which enters only   *)
(*    through the set of the indices). That the sector is not zero is        *)
(*    rh_graded_sector_nonzero k a n d (a nonzero value on the carrier of    *)
(*    the sector view).                                                      *)
(*  - The cost is rh_graded_cost k a P n d, with the price value function P  *)
(*    (Tensor/rh_price_view_cost.ml); the rate is rh_graded_rate (the cost   *)
(*    enters as rh_bot_unbot (&0) of it); the pressure is                    *)
(*    rh_graded_pressure k a P, the lib_ereal_sup of the rates (the sup of   *)
(*    the empty set is bottom).                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_ereal.ml";;
needs "RH/rh_pressure_sector_word.ml";;
needs "Tensor/rh_price_view_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Graded arrays.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_graded_INDUCT,rh_graded_RECURSION = define_type
 "rh_graded = RhGraded ((real^2)view) (idx->bool) (idx->real^2)
                       (idx->bool) (idx->real^2)
                       ((idx->num)#(idx->num)->real)
                       (idx->(idx->num)#(idx->num)->A)";;

let rh_graded_label = define
 `rh_graded_label (RhGraded lb xs rw is tp sc cf:(A)rh_graded) = lb`;;

let rh_graded_x = define
 `rh_graded_x (RhGraded lb xs rw is tp sc cf:(A)rh_graded) = xs`;;

let rh_graded_row = define
 `rh_graded_row (RhGraded lb xs rw is tp sc cf:(A)rh_graded) = rw`;;

let rh_graded_i = define
 `rh_graded_i (RhGraded lb xs rw is tp sc cf:(A)rh_graded) = is`;;

let rh_graded_tap = define
 `rh_graded_tap (RhGraded lb xs rw is tp sc cf:(A)rh_graded) = tp`;;

let rh_graded_score = define
 `rh_graded_score (RhGraded lb xs rw is tp sc cf:(A)rh_graded) = sc`;;

let rh_graded_coeff = define
 `rh_graded_coeff (RhGraded lb xs rw is tp sc cf:(A)rh_graded) = cf`;;

let rh_graded_l = new_definition
 `rh_graded_l (a:(A)rh_graded) = rh_view_carrier (rh_graded_label a)`;;

(* ------------------------------------------------------------------------- *)
(* Degrees.                                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_graded_degs = new_definition
 `rh_graded_degs (Xs:X->bool) (Is:I->bool) =
    {d:(X->num)#(I->num) | (!x. ~(x IN Xs) ==> FST d x = 0) /\
                           (!i. ~(i IN Is) ==> SND d i = 0)}`;;

let rh_graded_deg_zero = new_definition
 `rh_graded_deg_zero = ((\x:X. 0),(\i:I. 0))`;;

let rh_graded = new_definition
 `rh_graded (k:A ring) (a:(A)rh_graded) <=>
    FINITE (rh_graded_l a) /\ FINITE (rh_graded_x a) /\
    FINITE (rh_graded_i a) /\
    (!l d. l IN rh_graded_l a /\
           d IN rh_graded_degs (rh_graded_x a) (rh_graded_i a)
           ==> rh_graded_coeff a l d IN ring_carrier k) /\
    (!d e. d IN rh_graded_degs (rh_graded_x a) (rh_graded_i a) /\
           e IN rh_graded_degs (rh_graded_x a) (rh_graded_i a)
           ==> rh_graded_score a (rh_graded_deg_add d e) =
               rh_graded_score a d + rh_graded_score a e)`;;

let rh_graded_deg_rel = new_definition
 `rh_graded_deg_rel (a:(A)rh_graded) (s:real^2)
                    (d:(idx->num)#(idx->num)) (e:(idx->num)#(idx->num)) <=>
    (!x. x IN rh_graded_x a /\ s = rh_graded_row a x ==> FST d x = FST e x) /\
    (!i. i IN rh_graded_i a /\ s = rh_graded_tap a i ==> SND d i = SND e i)`;;

(* ------------------------------------------------------------------------- *)
(* Codes of degrees, words and sector indices.                               *)
(* ------------------------------------------------------------------------- *)

let rh_graded_ixnum = new_definition
 `rh_graded_ixnum (c:idx) = @n. c = Ixn n`;;

let rh_graded_deg_code = new_definition
 `rh_graded_deg_code (Xs:idx->bool) (Is:idx->bool)
                     (d:(idx->num)#(idx->num)) =
    ixpair (ixfun Xs (\x. Ixn (FST d x))) (ixfun Is (\i. Ixn (SND d i)))`;;

let rh_graded_deg_decode = new_definition
 `rh_graded_deg_decode (Xs:idx->bool) (Is:idx->bool) (c:idx) =
    ((\x. if x IN Xs then rh_graded_ixnum (ixapp Xs (ixfst c) x) else 0),
     (\i. if i IN Is then rh_graded_ixnum (ixapp Is (ixsnd c) i) else 0))`;;

let rh_graded_degrees = new_definition
 `rh_graded_degrees (a:(A)rh_graded) =
    rh_graded_degs (rh_graded_x a) (rh_graded_i a)`;;

let rh_graded_code = new_definition
 `rh_graded_code (a:(A)rh_graded) (d:(idx->num)#(idx->num)) =
    rh_graded_deg_code (rh_graded_x a) (rh_graded_i a) d`;;

let rh_graded_decode = new_definition
 `rh_graded_decode (a:(A)rh_graded) (c:idx) =
    rh_graded_deg_decode (rh_graded_x a) (rh_graded_i a) c`;;

let rh_graded_word_code = new_definition
 `rh_graded_word_code (Xs:idx->bool) (Is:idx->bool) (n:num)
                      (w:num->(idx->num)#(idx->num)) =
    ixfun {i | i < n} (\i. rh_graded_deg_code Xs Is (w i))`;;

let rh_graded_word_decode = new_definition
 `rh_graded_word_decode (Xs:idx->bool) (Is:idx->bool) (n:num) (c:idx) =
    \i. if i < n then rh_graded_deg_decode Xs Is (ixapp {j | j < n} c i)
        else rh_graded_deg_zero`;;

let rh_graded_word_codes = new_definition
 `rh_graded_word_codes (Xs:idx->bool) (Is:idx->bool) (n:num)
                       (d:(idx->num)#(idx->num)) =
    IMAGE (rh_graded_word_code Xs Is n) (rh_graded_word rh_graded_deg_add n d)`;;

let rh_graded_indices = new_definition
 `rh_graded_indices (Ls:idx->bool) (Xs:idx->bool) (Is:idx->bool) (n:num)
                    (d:(idx->num)#(idx->num)) =
    ixprod (ixpow Ls n) (rh_graded_word_codes Xs Is n d)`;;

let RH_GRADED_FINITE = prove
 (`!(k:A ring) a.
        rh_graded k a
        ==> FINITE (rh_graded_l a) /\ FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a)`,
  SIMP_TAC[rh_graded]);;

let RH_GRADED_IXNUM_IXN = prove
 (`!n. rh_graded_ixnum (Ixn n) = n`,
  ASM_SMT_TAC[rh_graded_ixnum]);;

let RH_GRADED_DEG_CODE = prove
 (`!(Xs:idx->bool) Is d c.
        FINITE Xs /\ FINITE Is
        ==> (d IN rh_graded_degs Xs Is
             ==> rh_graded_deg_decode Xs Is (rh_graded_deg_code Xs Is d) = d) /\
            (c IN IMAGE (rh_graded_deg_code Xs Is) (rh_graded_degs Xs Is)
             ==> rh_graded_deg_decode Xs Is c IN rh_graded_degs Xs Is /\
                 rh_graded_deg_code Xs Is (rh_graded_deg_decode Xs Is c) = c)`,
  SUBGOAL_THEN
   `!(Xs:idx->bool) Is d.
        FINITE Xs /\ FINITE Is /\ d IN rh_graded_degs Xs Is
        ==> rh_graded_deg_decode Xs Is (rh_graded_deg_code Xs Is d) = d`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_graded_degs; IN_ELIM_THM; rh_graded_deg_decode;
                rh_graded_deg_code; TR_BASIC_IXPAIR] THEN
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN
    REWRITE_TAC[PAIR_EQ; FUN_EQ_THM] THEN CONJ_TAC THEN X_GEN_TAC `y:idx` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; RH_GRADED_IXNUM_IXN];
    ASM_SMT_TAC[IN_IMAGE]]);;

let RH_GRADED_TRANSFORM_DECODE_CODE = prove
 (`!(a:(A)rh_graded) d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a
        ==> rh_graded_decode a (rh_graded_code a d) = d`,
  ASM_SIMP_TAC[rh_graded_decode; rh_graded_code; rh_graded_degrees; RH_GRADED_DEG_CODE]);;

let RH_GRADED_PRES_DECODE_CODE = prove
 (`!(a:(A)rh_graded) d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a
        ==> rh_graded_decode a (rh_graded_code a d) = d`,
  MATCH_ACCEPT_TAC RH_GRADED_TRANSFORM_DECODE_CODE);;

let RH_GRADED_WORD_LETTER_LEMMA = prove
 (`!(Xs:X->bool) (Is:I->bool) n d w i.
        d IN rh_graded_degs Xs Is /\ w IN rh_graded_word rh_graded_deg_add n d
        ==> w i IN rh_graded_degs Xs Is`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i:num < n` THENL
   [MP_TAC(ISPECL [`rh_graded_deg_add:(X->num)#(I->num)->(X->num)#(I->num)->(X->num)#(I->num)`;
                   `n:num`; `d:(X->num)#(I->num)`; `w:num->(X->num)#(I->num)`; `i:num`]
           RH_GRADED_WORD_LE) THEN
    ASM_REWRITE_TAC[RH_GRADED_DEG_ADD_MONOIDAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(X->num)#(I->num)` (SUBST_ALL_TAC o SYM)) THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    ASM_SIMP_TAC[rh_graded_degs; IN_ELIM_THM; rh_graded_prod_op; rh_graded_fun_op; ADD_EQ_0];
    UNDISCH_TAC `w IN rh_graded_word rh_graded_deg_add n (d:(X->num)#(I->num))` THEN
    REWRITE_TAC[rh_graded_word; IN_ELIM_THM; RH_GRADED_DEG_ADD_MONOIDAL] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[rh_graded_degs; IN_ELIM_THM]]);;

let RH_GRADED_WORD_CODE = prove
 (`!(Xs:idx->bool) Is n d w.
        FINITE Xs /\ FINITE Is /\ d IN rh_graded_degs Xs Is /\
        w IN rh_graded_word rh_graded_deg_add n d
        ==> (!i. w i IN rh_graded_degs Xs Is) /\
            rh_graded_word_decode Xs Is n (rh_graded_word_code Xs Is n w) = w`,
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[RH_GRADED_WORD_LETTER_LEMMA]; ALL_TAC] THEN
  REWRITE_TAC[rh_graded_word_decode; rh_graded_word_code; FUN_EQ_THM] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RH_GRADED_DEG_CODE; RH_GRADED_WORD_LETTER_LEMMA];
    UNDISCH_TAC `w IN rh_graded_word rh_graded_deg_add n (d:(idx->num)#(idx->num))` THEN
    REWRITE_TAC[rh_graded_word; IN_ELIM_THM; RH_GRADED_DEG_ADD_MONOIDAL;
                rh_graded_deg_zero] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]]);;

let RH_GRADED_PRES_INDICES_LETTER = prove
 (`!(a:(A)rh_graded) N d x.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a /\
        x IN rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a)
                               N d
        ==> ?w. w IN rh_graded_word rh_graded_deg_add N d /\
                ixfst x IN ixpow (rh_graded_l a) N /\
                ixpair (ixfst x) (ixsnd x) = x /\
                ixsnd x = rh_graded_word_code (rh_graded_x a) (rh_graded_i a) N w /\
                (!i. i < N
                     ==> ixapp {j | j < N} (ixfst x) i IN rh_graded_l a /\
                         ixapp {j | j < N} (ixsnd x) i = rh_graded_code a (w i) /\
                         rh_graded_decode a (ixapp {j | j < N} (ixsnd x) i) = w i /\
                         w i IN rh_graded_degrees a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_graded_indices] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  UNDISCH_TAC `ixsnd x IN rh_graded_word_codes (rh_graded_x (a:(A)rh_graded))
                 (rh_graded_i a) N d` THEN
  REWRITE_TAC[rh_graded_word_codes; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:num->(idx->num)#(idx->num)` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_graded_degrees]) THEN
  ASM_SIMP_TAC[rh_graded_degrees; RH_GRADED_WORD_LETTER_LEMMA; rh_graded_word_code;
    rh_graded_code; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM ixpow];
    ASM_SMT_TAC[rh_graded_decode; RH_GRADED_DEG_CODE;
      RH_GRADED_WORD_LETTER_LEMMA]]);;

let RH_GRADED_TRANSFORM_INDICES_LETTER = prove
 (`!(a:(A)rh_graded) N d x.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a /\
        x IN rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a)
                               N d
        ==> ?w. w IN rh_graded_word rh_graded_deg_add N d /\
                ixsnd x = rh_graded_word_code (rh_graded_x a) (rh_graded_i a) N w /\
                (!i. i < N
                     ==> ixapp {j | j < N} (ixfst x) i IN rh_graded_l a /\
                         rh_graded_decode a (ixapp {j | j < N} (ixsnd x) i) = w i /\
                         w i IN rh_graded_degrees a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_GRADED_PRES_INDICES_LETTER) THEN MESON_TAC[]);;

let RH_GRADED_TRANSFORM_SCORE_ITERATE = prove
 (`!(k:A ring) (a:(A)rh_graded).
        rh_graded k a
        ==> !s:K->bool. FINITE s
            ==> !f. (!i. i IN s ==> f i IN rh_graded_degrees a)
                    ==> iterate rh_graded_deg_add s f IN rh_graded_degrees a /\
                        rh_graded_score a (iterate rh_graded_deg_add s f) =
                        sum s (\i. rh_graded_score a (f i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(CONJUNCT2(INST_TYPE [`:idx`,`:X`; `:idx`,`:I`]
                   RH_GRADED_DEG_ADD_MONOIDAL)) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_graded_deg_zero IN rh_graded_degrees (a:(A)rh_graded) /\
    (!d e. d IN rh_graded_degrees a /\ e IN rh_graded_degrees a
           ==> rh_graded_deg_add d e IN rh_graded_degrees a) /\
    (!d e. d IN rh_graded_degrees a /\ e IN rh_graded_degrees a
           ==> rh_graded_score a (rh_graded_deg_add d e) =
               rh_graded_score a d + rh_graded_score a e)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `rh_graded (k:A ring) (a:(A)rh_graded)` THEN
    ASM_SIMP_TAC[rh_graded; rh_graded_degrees; rh_graded_degs; IN_ELIM_THM; rh_graded_deg_zero;
      rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op; ADD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded_score (a:(A)rh_graded) rh_graded_deg_zero = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op; rh_graded_deg_zero];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[ITERATE_CLAUSES; FORALL_IN_INSERT; SUM_CLAUSES] THEN
  ASM_SMT_TAC[rh_graded_deg_zero]);;

(* ------------------------------------------------------------------------- *)
(* Sectors and the degree and sector views.                                  *)
(* ------------------------------------------------------------------------- *)

let rh_graded_sector = new_definition
 `rh_graded_sector (k:A ring) (a:(A)rh_graded) (n:num)
                   (d:(idx->num)#(idx->num)) =
    \z. ring_product k {i | i < n}
          (\i. rh_graded_coeff a (ixapp {j | j < n} (ixfst z) i)
                 (rh_graded_decode a (ixapp {j | j < n} (ixsnd z) i)))`;;

let rh_graded_place = new_definition
 `rh_graded_place (J:idx->bool) (loc:idx->real^2) =
    rh_view_pi J (\j. rh_view_atom (loc j) (IMAGE Ixn (:num)))`;;

let rh_graded_degree_view = new_definition
 `rh_graded_degree_view (a:(A)rh_graded) =
    rh_view_prod (rh_graded_place (rh_graded_x a) (rh_graded_row a))
                 (rh_graded_place (rh_graded_i a) (rh_graded_tap a))`;;

let RH_GRADED_PLACE_REL = prove
 (`!(J:idx->bool) loc s x y.
        FINITE J
        ==> rh_view_carrier (rh_graded_place J loc) =
            ixpi J (\j. IMAGE Ixn (:num)) /\
            (rh_view_rel (rh_graded_place J loc) s x y <=>
             x IN ixpi J (\j. IMAGE Ixn (:num)) /\
             y IN ixpi J (\j. IMAGE Ixn (:num)) /\
             !j. j IN J /\ s = loc j ==> ixapp J x j = ixapp J y j)`,
  SIMP_TAC[rh_graded_place; RH_VIEW_REL_PI; RH_VIEW_REL_ATOM] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

let RH_GRADED_DEGREE_VIEW_REL = prove
 (`!(a:(A)rh_graded) s d e.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a)
        ==> rh_view_carrier (rh_graded_degree_view a) =
            IMAGE (rh_graded_code a) (rh_graded_degrees a) /\
            (d IN rh_graded_degrees a /\ e IN rh_graded_degrees a
             ==> (rh_view_rel (rh_graded_degree_view a) s
                    (rh_graded_code a d) (rh_graded_code a e) <=>
                  rh_graded_deg_rel a s d e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_graded_degree_view; RH_VIEW_REL_PROD; RH_VIEW_REL_PROD_PAIR;
               RH_GRADED_PLACE_REL; rh_graded_code; rh_graded_deg_code;
               rh_graded_degrees] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; TR_BASIC_IN_IXPROD] THEN
    X_GEN_TAC `c:idx` THEN
    REWRITE_TAC[rh_graded_code; rh_graded_deg_code; TR_BASIC_IN_IXPI;
                IN_IMAGE; IN_UNIV] THEN
    EQ_TAC THEN STRIP_TAC THENL
     [EXISTS_TAC `((\x. if x IN rh_graded_x (a:(A)rh_graded)
                       then rh_graded_ixnum (g x) else 0),
                   (\i. if i IN rh_graded_i a
                       then rh_graded_ixnum (g' i) else 0))` THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ; rh_graded_degs;
                   IN_ELIM_THM] THEN
      ASM_SMT_TAC[RH_GRADED_IXNUM_IXN];
      ASM_SMT_TAC[]];
    STRIP_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; IN_IMAGE; IN_UNIV;
                 TR_BASIC_IXAPP_IXFUN; TR_BASIC_IDX_INJ; rh_graded_deg_rel] THEN
    SMT_TAC[]]);;

let rh_graded_sector_view = new_definition
 `rh_graded_sector_view (a:(A)rh_graded) (n:num) (d:(idx->num)#(idx->num)) =
    rh_view_prod (rh_view_pow (rh_view_center (rh_graded_label a)) n)
      (rh_view_comap
         (rh_graded_word_codes (rh_graded_x a) (rh_graded_i a) n d)
         (rh_view_pow (rh_graded_degree_view a) n) (\c. c))`;;

let RH_GRADED_WORD_CODES_SUBSET = prove
 (`!(a:(A)rh_graded) n d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a
        ==> rh_graded_word_codes (rh_graded_x a) (rh_graded_i a) n d SUBSET
            ixpow (rh_view_carrier (rh_graded_degree_view a)) n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL; SUBSET; rh_graded_word_codes;
    FORALL_IN_IMAGE; rh_graded_word_code; ixpow] THEN
  X_GEN_TAC `w:num->(idx->num)#(idx->num)` THEN DISCH_TAC THEN
  SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[IN_IMAGE; rh_graded_code; rh_graded_degrees; RH_GRADED_WORD_LETTER_LEMMA]);;

let RH_GRADED_SECTOR_VIEW_CARRIER = prove
 (`!(a:(A)rh_graded) n d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a
        ==> rh_view_carrier (rh_graded_sector_view a n d) =
            rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a)
                              n d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_graded_sector_view; rh_graded_indices; RH_VIEW_REL_PROD;
              RH_VIEW_REL_POW; RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP;
              rh_graded_l] THEN
  AP_TERM_TAC THEN
  ASM_SMT_TAC[RH_GRADED_WORD_CODES_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Cost, rate and pressure.                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_graded_cost = new_definition
 `rh_graded_cost (k:A ring) (a:(A)rh_graded)
                 (P:plane_price) (n:num)
                 (d:(idx->num)#(idx->num)) =
    rh_price_cost k P (rh_graded_sector_view a n d) (rh_graded_sector k a n d)`;;

let rh_graded_rate = new_definition
 `rh_graded_rate (k:A ring) (a:(A)rh_graded)
                 (P:plane_price) (n:num)
                 (d:(idx->num)#(idx->num)) =
    (rh_bot_unbot (&0) (rh_graded_cost k a P n d) + rh_graded_score a d) / &n`;;

let rh_graded_sector_nonzero = new_definition
 `rh_graded_sector_nonzero (k:A ring) (a:(A)rh_graded) (n:num)
                           (d:(idx->num)#(idx->num)) <=>
    ?z. z IN rh_view_carrier (rh_graded_sector_view a n d) /\
        ~(rh_graded_sector k a n d z = ring_0 k)`;;

let rh_graded_pressure = new_definition
 `rh_graded_pressure (k:A ring) (a:(A)rh_graded)
                     (P:plane_price) =
    lib_ereal_sup
      {lib_ereal (rh_graded_rate k a P n d) | n,d |
       0 < n /\ d IN rh_graded_degrees a /\ rh_graded_sector_nonzero k a n d}`;;
