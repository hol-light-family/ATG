(* ========================================================================= *)
(* Separation into blocks. Tensor classes are onto and detect mutual         *)
(* restriction (RH_TENSOR_RATE_TENSOR_CLASS_ONTO, _TENSOR_CLASS_EQ); zero    *)
(* padding along a local injection preserves the class                       *)
(* (_TENSOR_CLASS_EMBED); the literal block direct sum gives readable        *)
(* pieces (the reading rules, RH_TENSOR_RATE_READING_RULES); multiplexing    *)
(* local matrices across readable pieces (RH_TENSOR_RATE_MULTIPLEX), and     *)
(* the restrictions of a readable direct sum are the sums of restrictions    *)
(* of the pieces (RH_TENSOR_RATE_READS_RES).                                 *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_semiring.ml,                              *)
(* Tensor/rh_tensor_rate_layout.ml, Tensor/rh_tensor_rate_support.ml).       *)
(* - The sites form finite site sets s; layouts on s are layouts with        *)
(*   support in s; tensors take values in the carrier on the format.         *)
(* - Local matrices are f:S->idx->A with rh_tensor_rate_leg_maps L M f, and  *)
(*   applying them to a tensor t (a product over the sites) is               *)
(*   rh_tensor_rate_send k Js L f t over an explicit finite site set Js      *)
(*   (Tensor/rh_tensor_rate_layout.ml); the entries f s z are in the carrier *)
(*   on the product format.                                                  *)
(* - That e is injective is stated on the format (formats are sets).         *)
(* - The range of rh_tensor_rate_embed_block J j is its image of             *)
(*   ixpi J (Al j).                                                          *)
(* - The cartesian layouts rh_tensor_rate_cart need finite alphabets         *)
(*   (layouts have finite formats), so the statements about them carry       *)
(*   finiteness hypotheses.                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_semiring.ml";;
needs "Tensor/rh_tensor_rate_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Classes.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_TENSOR_CLASS_ONTO = prove
 (`!(k:A ring) (s:S->bool) c.
        c IN rh_tensor_rate_tensor_classes k s
        ==> ?x. x IN rh_tensor_rate_objs k s /\ rh_tensor_rate_tensor_class k s x = c`,
  REWRITE_TAC[rh_tensor_rate_tensor_classes; IN_IMAGE] THEN MESON_TAC[]);;

let RH_TENSOR_RATE_OBJS_OBJ = prove
 (`!(k:A ring) (s:S->bool) x.
        x IN rh_tensor_rate_objs k s ==> x IN tr_schanuel_tensor_price_obj k`,
  SIMP_TAC[rh_tensor_rate_objs; IN_ELIM_THM]);;

let RH_TENSOR_RATE_TENSOR_CLASS_EQ = prove
 (`!(k:A ring) (s:S->bool) x y.
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s
        ==> (rh_tensor_rate_tensor_class k s x = rh_tensor_rate_tensor_class k s y <=>
             tr_schanuel_tensor_price_obj_res k x y /\
             tr_schanuel_tensor_price_obj_res k y x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM rh_tensor_rate_mutual_setoid; rh_tensor_rate_tensor_class; EXTENSION;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_MUTUAL_SETOID_EQUIV; RH_TENSOR_RATE_OBJS_OBJ]);;

let RH_TENSOR_RATE_EMBED_SUM_LEMMA = prove
 (`!(k:A ring) X Y (e:idx->idx) t u y.
        (!x x'. x IN X /\ x' IN X /\ e x = e x' ==> x = x') /\
        (!x. x IN X ==> t x IN ring_carrier k) /\
        (!x. x IN X ==> u (e x) = t x) /\
        (!y. y IN Y /\ ~(?x. x IN X /\ e x = y) ==> u y = ring_0 k) /\ y IN Y
        ==> ring_sum k X (\x. ring_mul k (t x)
                                (if e x = y then ring_1 k else ring_0 k)) = u y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_sum k X (\x. ring_mul k (t x)
                     (if (e:idx->idx) x = y then ring_1 k else ring_0 k)) =
                ring_sum k X (\x. if e x = y then t x else ring_0 (k:A ring))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `?x. x IN X /\ (e:idx->idx) x = y` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_sum k X (\x. if (e:idx->idx) x = y then t x else ring_0 (k:A ring)) =
                  ring_sum k X (\x. if x = x0 then t x0 else ring_0 k)` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ];
      ASM_SIMP_TAC[RING_SUM_DELTA] THEN ASM_MESON_TAC[]];
    ASM_SMT_TAC[RING_SUM_EQ_0]]);;

let RH_TENSOR_RATE_TENSOR_CLASS_EMBED = prove
 (`!(k:A ring) (s:S->bool) (L:(S)layout) (M:(S)layout) e t u.
        field k /\
        tr_tensor_layout_supp L SUBSET s /\ tr_tensor_layout_supp M SUBSET s /\
        tr_tensor_layout_local L M e /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\ e x = e y
               ==> x = y) /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> u (e x) = t x) /\
        (!y. y IN tr_tensor_layout_fmt M /\
             ~(?x. x IN tr_tensor_layout_fmt L /\ e x = y)
             ==> u y = ring_0 k)
        ==> rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (L,t)) =
            rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (M,u))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN tr_tensor_layout_fmt (M:(S)layout) ==> u y IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_EQ; RH_TENSOR_RATE_OBJS_RAW;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; tr_schanuel_tensor_price_raw] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
    EXISTS_TAC `\y. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
                  (\x. ring_mul k ((t:idx->A) x)
                     ((\p. if (e:idx->idx) (ixfst p) = ixsnd p then ring_1 k else ring_0 k)
                      (ixpair x y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_KERNEL THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN
      EXISTS_TAC `M:(S)layout` THEN REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND] THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_COMP; TR_TENSOR_LAYOUT_LOCAL_FST];
      X_GEN_TAC `y:idx` THEN DISCH_TAC THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
      MATCH_MP_TAC RH_TENSOR_RATE_EMBED_SUM_LEMMA THEN
      EXISTS_TAC `tr_tensor_layout_fmt (M:(S)layout)` THEN ASM_SMT_TAC[]];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_CONGR; TR_TENSOR_LAYOUT_RES_PULL]]);;

(* ------------------------------------------------------------------------- *)
(* Blocks.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_REL_CART = prove
 (`!(J:S->bool) (A:S->idx->bool).
        FINITE J /\ (!s. s IN J ==> FINITE (A s))
        ==> tr_tensor_layout_fmt (rh_tensor_rate_cart J A) = ixpi J A /\
            !t x y. tr_tensor_layout_rel (rh_tensor_rate_cart J A) t x y <=>
                    x IN ixpi J A /\ y IN ixpi J A /\
                    (t IN J ==> ixapp J x t = ixapp J y t)`,
  ASM_SMT_TAC[TR_BASIC_IXPI_EQ; TR_TENSOR_LAYOUT_REL_ATOM; rh_tensor_rate_cart;
    TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXAPP_IN_IXPI]);;

let RH_TENSOR_RATE_SUPP_CART = prove
 (`!(J:S->bool) (A:S->idx->bool).
        FINITE J /\ (!s. s IN J ==> FINITE (A s))
        ==> tr_tensor_layout_supp (rh_tensor_rate_cart J A) SUBSET J`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_cart] THEN
  TRANS_TAC SUBSET_TRANS `UNIONS {tr_tensor_layout_supp (tr_tensor_layout_atom i ((A:S->idx->bool)
    i)) | i IN J}` THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PI; UNIONS_SUBSET; TR_TENSOR_LAYOUT_SUPP_ATOM]);;

let RH_TENSOR_RATE_BLOCK_CARRIER = prove
 (`!(k:A ring) (J:S->bool) (Al:idx->S->idx->bool) j t y.
        (!x. x IN ixpi J (Al j) ==> t x IN ring_carrier k)
        ==> rh_tensor_rate_block k J Al j t y IN ring_carrier k`,
  ASM_SMT_TAC[rh_tensor_rate_block; RING_0]);;

let RH_TENSOR_RATE_EMBED_BLOCK_INJ = prove
 (`!(J:S->bool) (Al:idx->S->idx->bool) j x y.
        FINITE J /\ x IN ixpi J (Al j) /\ y IN ixpi J (Al j) /\
        rh_tensor_rate_embed_block J j x = rh_tensor_rate_embed_block J j y
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`J:S->bool`; `(Al:idx->S->idx->bool) j`;
                       `(Al:idx->S->idx->bool) j`] TR_BASIC_IXPI_EXT) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:S` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\z. ixsnd (ixapp (J:S->bool) z (a:S))`) THEN
  ASM_SIMP_TAC[rh_tensor_rate_embed_block; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR]);;

let RH_TENSOR_RATE_EMBED_BLOCK_LOCAL = prove
 (`!(J:S->bool) (Js:idx->bool) (Al:idx->S->idx->bool) j.
        FINITE J /\ FINITE Js /\ j IN Js /\
        (!i a. i IN Js /\ a IN J ==> FINITE (Al i a))
        ==> tr_tensor_layout_local (rh_tensor_rate_cart J (Al j))
              (rh_tensor_rate_cart J (\a. ixsigma Js (\i. Al i a)))
              (rh_tensor_rate_embed_block J j)`,
  ASM_SMT_TAC[TR_BASIC_FINITE_IXSIGMA; tr_tensor_layout_local; RH_TENSOR_RATE_REL_CART;
    rh_tensor_rate_embed_block; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN;
    TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXAPP_IN_IXPI]);;

let RH_TENSOR_RATE_BLOCK_EMBED = prove
 (`!(k:A ring) (J:S->bool) (Al:idx->S->idx->bool) j t x.
        FINITE J /\ x IN ixpi J (Al j)
        ==> rh_tensor_rate_block k J Al j t (rh_tensor_rate_embed_block J j x) = t x`,
  ASM_SMT_TAC[rh_tensor_rate_block; RH_TENSOR_RATE_EMBED_BLOCK_INJ]);;

let RH_TENSOR_RATE_BLOCK_ZERO = prove
 (`!(k:A ring) (J:S->bool) (Al:idx->S->idx->bool) j t y.
        ~(?x. x IN ixpi J (Al j) /\ rh_tensor_rate_embed_block J j x = y)
        ==> rh_tensor_rate_block k J Al j t y = ring_0 k`,
  REWRITE_TAC[rh_tensor_rate_block] THEN MESON_TAC[]);;

let RH_TENSOR_RATE_TENSOR_CLASS_BLOCK = prove
 (`!(k:A ring) (s:S->bool) (Js:idx->bool) (Al:idx->S->idx->bool) j t.
        field k /\ FINITE s /\ FINITE Js /\ j IN Js /\
        (!i a. i IN Js /\ a IN s ==> FINITE (Al i a)) /\
        (!x. x IN ixpi s (Al j) ==> t x IN ring_carrier k)
        ==> rh_tensor_rate_tensor_class k s
              (tr_schanuel_tensor_price_raw_obj k
                 (rh_tensor_rate_cart s (\a. ixsigma Js (\i. Al i a)),
                  rh_tensor_rate_block k s Al j t)) =
            rh_tensor_rate_tensor_class k s
              (tr_schanuel_tensor_price_raw_obj k (rh_tensor_rate_cart s (Al j),t))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RH_TENSOR_RATE_TENSOR_CLASS_EMBED THEN
  EXISTS_TAC `rh_tensor_rate_embed_block (s:S->bool) j` THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSIGMA; RH_TENSOR_RATE_REL_CART] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_TENSOR_RATE_SUPP_CART THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RH_TENSOR_RATE_SUPP_CART THEN ASM_SIMP_TAC[TR_BASIC_FINITE_IXSIGMA];
    MATCH_MP_TAC RH_TENSOR_RATE_EMBED_BLOCK_LOCAL THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[RH_TENSOR_RATE_EMBED_BLOCK_INJ];
    ASM_SMT_TAC[RH_TENSOR_RATE_BLOCK_EMBED];
    ASM_SMT_TAC[RH_TENSOR_RATE_BLOCK_ZERO]]);;

let RH_TENSOR_RATE_BLOCK_SITE = prove
 (`!(k:A ring) (J:S->bool) (Al:idx->S->idx->bool) j t x a.
        FINITE J /\ a IN J /\ ~(rh_tensor_rate_block k J Al j t x = ring_0 k)
        ==> ixfst (ixapp J x a) = j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_tensor_rate_block] THEN
  ASM_SMT_TAC[rh_tensor_rate_embed_block; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR]);;

let RH_TENSOR_RATE_READS_BLOCK = prove
 (`!(k:A ring) (s:S->bool) (Js:idx->bool) (Al:idx->S->idx->bool) t a.
        FINITE s /\ FINITE Js /\ (!i b. i IN Js /\ b IN s ==> FINITE (Al i b)) /\
        a IN s
        ==> rh_tensor_rate_reads k Js
              (rh_tensor_rate_cart s (\b. ixsigma Js (\i. Al i b)))
              (\j. rh_tensor_rate_block k s Al j (t j)) a`,
  ASM_SMT_TAC[TR_BASIC_FINITE_IXSIGMA; RH_TENSOR_RATE_REL_CART; rh_tensor_rate_reads;
    RH_TENSOR_RATE_BLOCK_SITE]);;

let RH_TENSOR_RATE_READING_RULES = prove
 (`!(k:A ring) (s:S->bool). field k /\ FINITE s ==> rh_tensor_rate_reading_rules k s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_reading_rules] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_BLOCK_EMBED; RH_TENSOR_RATE_BLOCK_ZERO];
    ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_BLOCK];
    ASM_SMT_TAC[RH_TENSOR_RATE_READS_BLOCK];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?(Al:idx->S->idx->bool) (u:idx->idx->A).
        !j. j IN J
            ==> (!a. a IN s ==> FINITE (Al j a)) /\
                (!y. y IN ixpi s (Al j) ==> u j y IN ring_carrier k) /\
                rh_tensor_rate_tensor_class k s
                  (tr_schanuel_tensor_price_raw_obj k (rh_tensor_rate_cart s (Al j),u j)) =
                x j`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:idx`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RH_TENSOR_RATE_TENSOR_CLASS_ONTO) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `z:(S)layout#(idx->A)`]
      RH_TENSOR_RATE_OBJ_CART) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[rh_tensor_rate_objs; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[RH_TENSOR_RATE_REL_CART];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`rh_tensor_rate_cart (s:S->bool) (\a. ixsigma J (\j. (Al:idx->S->idx->bool) j a))`;
    `\j. rh_tensor_rate_block (k:A ring) (s:S->bool) Al j ((u:idx->idx->A) j)`] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSIGMA; RH_TENSOR_RATE_SUPP_CART; RH_TENSOR_RATE_BLOCK_CARRIER;
    RH_TENSOR_RATE_READS_BLOCK; RH_TENSOR_RATE_TENSOR_CLASS_BLOCK]);;

(* ------------------------------------------------------------------------- *)
(* Multiplexing.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_READS_DECODE = prove
 (`!(k:A ring) (J:B->bool) (L:(S)layout) (t:B->idx->A) a.
        ~(J = {}) /\ rh_tensor_rate_reads k J L t a
        ==> ?d. (!x. x IN tr_tensor_layout_fmt L ==> d x IN J) /\
                tr_tensor_layout_at L a d /\
                !j x. j IN J /\ x IN tr_tensor_layout_fmt L /\ ~(t j x = ring_0 k)
                      ==> d x = j`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x. if ?j y. j IN (J:B->bool) /\ tr_tensor_layout_rel (L:(S)layout) a x y /\
                          ~((t:B->idx->A) j y = ring_0 k)
                  then @j. j IN J /\ ?y. tr_tensor_layout_rel L a x y /\ ~(t j y = ring_0 k)
                  else @j. j IN J` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[tr_tensor_layout_at] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `x':idx`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!y. tr_tensor_layout_rel (L:(S)layout) a x y <=>
                      tr_tensor_layout_rel L a x' y` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[TR_TENSOR_LAYOUT_SYMM; TR_TENSOR_LAYOUT_TRANS];
    ASM_SMT_TAC[rh_tensor_rate_reads; TR_TENSOR_LAYOUT_REFL]]);;

let RH_TENSOR_RATE_SEND_SUM = prove
 (`!(k:A ring) (Js:S->bool) (L:(S)layout) (M:(S)layout) f (J:B->bool) t.
        FINITE Js /\ FINITE J /\
        (!a p. a IN Js /\ p IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
               ==> f a p IN ring_carrier k) /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k)
        ==> !y. y IN tr_tensor_layout_fmt M
                ==> rh_tensor_rate_send k Js L f (\x. ring_sum k J (\j. t j x)) y =
                    ring_sum k J (\j. rh_tensor_rate_send k Js L f (t j) y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_send; rh_tensor_rate_factors_val] THEN
  SUBGOAL_THEN
   `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
      (\x. ring_mul k (ring_sum k (J:B->bool) (\j. (t:B->idx->A) j x))
                      (ring_product k Js (\s. (f:S->idx->A) s (ixpair x y)))) =
    ring_sum k (tr_tensor_layout_fmt L)
      (\x. ring_sum k J (\j. ring_mul k (t j x)
                       (ring_product k Js (\s. f s (ixpair x y)))))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_RMUL; RING_PRODUCT];
    MP_TAC(ISPECL [`k:A ring`;
      `\x j. ring_mul k ((t:B->idx->A) j x)
               (ring_product k Js (\s. (f:S->idx->A) s (ixpair x y)))`;
      `tr_tensor_layout_fmt (L:(S)layout)`; `J:B->bool`] RING_SUM_SWAP) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_PRODUCT]]);;

let RH_TENSOR_RATE_SEND_CONGR = prove
 (`!(k:A ring) (Js:S->bool) (L:(S)layout) (M:(S)layout) f g t.
        FINITE Js /\
        (!a p. a IN Js /\ p IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
               ==> f a p IN ring_carrier k /\ g a p IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        (!a x y. a IN Js /\ x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt M /\
                 ~(t x = ring_0 k)
                 ==> f a (ixpair x y) = g a (ixpair x y))
        ==> !y. y IN tr_tensor_layout_fmt M
                ==> rh_tensor_rate_send k Js L f t y = rh_tensor_rate_send k Js L g t y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_send; rh_tensor_rate_factors_val] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `(t:idx->A) x = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; RING_PRODUCT];
    AP_TERM_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ]]);;

let RH_TENSOR_RATE_IXFST_IN_PROD = prove
 (`!(L:(S)layout) M z.
        z IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
        ==> ixfst z IN tr_tensor_layout_fmt L /\ ixsnd z IN tr_tensor_layout_fmt M`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR]);;

let RH_TENSOR_RATE_MULTIPLEX = prove
 (`!(k:A ring) (Js:S->bool) (L:(S)layout) (M:(S)layout) (J:B->bool) t f.
        FINITE Js /\ FINITE J /\ ~(J = {}) /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!a. a IN Js ==> rh_tensor_rate_reads k J L t a) /\
        (!j. j IN J ==> rh_tensor_rate_leg_maps L M (f j)) /\
        (!j a p. j IN J /\ a IN Js /\
                 p IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
                 ==> f j a p IN ring_carrier k)
        ==> ?g. rh_tensor_rate_leg_maps L M g /\
                (!a z. ?j. j IN J /\ g a z = f j a z) /\
                !y. y IN tr_tensor_layout_fmt M
                    ==> rh_tensor_rate_send k Js L g (\x. ring_sum k J (\j. t j x)) y =
                        ring_sum k J (\j. rh_tensor_rate_send k Js L (f j) (t j) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?d. !a. a IN Js
            ==> (!x. x IN tr_tensor_layout_fmt (L:(S)layout) ==> d a x IN (J:B->bool)) /\
                tr_tensor_layout_at L a (d a) /\
                (!j x. j IN J /\ x IN tr_tensor_layout_fmt L /\
                       ~((t:B->idx->A) j x = ring_0 k) ==> d a x = j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[RH_TENSOR_RATE_READS_DECODE];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `j0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  ABBREV_TAC `g = \(a:S) z. if a IN Js /\ ixfst z IN tr_tensor_layout_fmt (L:(S)layout)
                        then (f:B->S->idx->A) ((d:S->idx->B) a (ixfst z)) a z
                        else f j0 a z` THEN
  SUBGOAL_THEN `!a p. a IN Js /\
                      p IN tr_tensor_layout_fmt (tr_tensor_layout_prod (L:(S)layout) (M:(S)layout))
                      ==> (g:S->idx->A) a p IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `g:S->idx->A` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_leg_maps; rh_tensor_rate_factors; tr_tensor_layout_at] THEN
   ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_IN; tr_tensor_layout_at;
     rh_tensor_rate_leg_maps; rh_tensor_rate_factors];
    ASM_SMT_TAC[];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `Js:S->bool`; `L:(S)layout`; `M:(S)layout`; `g:S->idx->A`;
                  `J:B->bool`; `t:B->idx->A`] RH_TENSOR_RATE_SEND_SUM) THEN
   ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
   MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `Js:S->bool`; `L:(S)layout`; `M:(S)layout`; `g:S->idx->A`;
                  `(f:B->S->idx->A) j`; `(t:B->idx->A) j`] RH_TENSOR_RATE_SEND_CONGR) THEN
   ASM_SMT_TAC[TR_BASIC_IXPAIR]]);;

let RH_TENSOR_RATE_READS_RES = prove
 (`!(k:A ring) (s:S->bool) (J:B->bool) (L:(S)layout) (M:(S)layout) t u.
        field k /\ FINITE s /\ ~(s = {}) /\ FINITE J /\
        tr_tensor_layout_supp L SUBSET s /\ tr_tensor_layout_supp M SUBSET s /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!a. a IN s ==> rh_tensor_rate_reads k J L t a)
        ==> (tr_tensor_layout_res k L (\x. ring_sum k J (\j. t j x)) M u <=>
             ?v. (!j. j IN J ==> tr_tensor_layout_res k L (t j) M (v j)) /\
                 !y. y IN tr_tensor_layout_fmt M ==> ring_sum k J (\j. v j y) = u y)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_RES_LEG_MAPS] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:S->idx->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\j. rh_tensor_rate_send k s L (f:S->idx->A) ((t:B->idx->A) j)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:B` THEN DISCH_TAC THEN EXISTS_TAC `f:S->idx->A` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `L:(S)layout`; `M:(S)layout`; `f:S->idx->A`;
                     `J:B->bool`; `t:B->idx->A`] RH_TENSOR_RATE_SEND_SUM) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->idx->A` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `J:B->bool = {}` THENL
   [EXISTS_TAC `\(a:S) (z:idx). ring_0 (k:A ring)` THEN
    REWRITE_TAC[rh_tensor_rate_leg_maps; rh_tensor_rate_factors; tr_tensor_layout_at;
                RING_0] THEN
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:idx`) THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[rh_tensor_rate_send; rh_tensor_rate_factors_val] THEN
    ASM_SMT_TAC[RING_SUM_EQ_0; RING_MUL_LZERO; RING_PRODUCT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "rh_tensor_rate_leg_maps")) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_TAC `ff:B->S->idx->A`) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `L:(S)layout`; `M:(S)layout`; `J:B->bool`;
                 `t:B->idx->A`; `ff:B->S->idx->A`] RH_TENSOR_RATE_MULTIPLEX) THEN
  ASM_SMT_TAC[RING_SUM_EQ]);;
