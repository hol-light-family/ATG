(* ========================================================================= *)
(* The twisted tensor on the plane (the algebra under the twist theorem of   *)
(* the ERH paper). For a tensor U on the two pages and a family pm of lane   *)
(* permutations indexed by tags, take for each tag the power of U with its   *)
(* lanes shuffled by pm at the unshared sites of the second page             *)
(* (rh_reflection_mirror_twist_packet), tag by the family on the controls    *)
(* and place on the plane (rh_reflection_mirror_twist_twist). Page factors   *)
(* contribute plain powers (RH_REFLECTION_MIRROR_TWIST_TWIST_FACTOR1,        *)
(* _TWIST_FACTOR2; for the second page a controlled permutation undoes the   *)
(* twist), products with a full twist regroup by relative permutation        *)
(* (_TWIST_PAIR), and full twists depend only on the size of the lane set    *)
(* (_TWIST_CONGR) and split on block permutations (_TWIST_BLOCKS).           *)
(*                                                                           *)
(*   rh_reflection_mirror_twist_action sg       the identity at INL x, sg at *)
(*                                              INR x                        *)
(*   rh_reflection_mirror_twist_placed U Ns     the repeated layout of U on  *)
(*                                              the plane                    *)
(*   rh_reflection_mirror_twist_packet k U Ns sg  the shuffled power of U    *)
(*   rh_reflection_mirror_twist_twist k S Ns Is pm U  the twist of U by pm   *)
(*   rh_reflection_mirror_twist_perms Ns, _perm_code Ns sg                   *)
(*                                              the codes in idx of the      *)
(*                                              permutations of Ns           *)
(*   rh_reflection_mirror_twist_full Ns c       the permutation with the     *)
(*                                              code c                       *)
(*   rh_reflection_mirror_twist_sum_congr f g   f at INL n, g at INR m       *)
(*   rh_reflection_mirror_twist_blocks Ns Ms z  the block permutation with   *)
(*                                              the code z                   *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_twist_shuffle.ml,                       *)
(* RH/rh_reflection_mirror_twist_tag.ml,                                     *)
(* RH/rh_reflection_mirror_pages.ml).                                        *)
(* - Coefficients are a ring k:A ring with field k. A raw tensor on the two  *)
(*   pages is a raw pair U:(real^2+real^2)layout#(idx->A) with               *)
(*   tr_schanuel_tensor_price_raw k U and support in the page sites (a       *)
(*   hypothesis of the theorems); its layout and its values are FST U and    *)
(*   SND U; products, maps, the unit and the label of raw tensors are        *)
(*   tr_schanuel_tensor_price_raw_prod k U V, _raw_map f V, _raw_one k,      *)
(*   _raw_label; objects and their operations as in                          *)
(*   RH/rh_reflection_mirror_twist_tag.ml.                                   *)
(* - Lanes: a finite set Ns:N->bool of any type; a permutation of the lanes  *)
(*   is sg:N->N with sg permutes Ns; the identity is \n. n.                  *)
(*   rh_reflection_mirror_twist_action sg (the identity on page one and sg   *)
(*   on the unshared sites of page two) is a function on all sites           *)
(*   real^2+real^2 (no S argument: the sites INR x with x in S are not page  *)
(*   sites). The number of lanes is CARD Ns.                                 *)
(* - Tags: a finite set Is of idx (not empty in                              *)
(*   RH_REFLECTION_MIRROR_TWIST_TWIST_NE), and the family of permutations    *)
(*   is pm:idx->N->N with pm i permutes Ns on Is. The tag sites are the set  *)
(*   S (a finite nonempty set of real^2) with the identity map. The tags of  *)
(*   a full twist are the permutations of the lanes: they are coded in idx   *)
(*   by rh_reflection_mirror_twist_perm_code Ns sg, the ixfun code over Ns   *)
(*   of the codes of the indicators of the values sg n (canonical for any    *)
(*   type N); the tag set is rh_reflection_mirror_twist_perms Ns and the     *)
(*   decoding is rh_reflection_mirror_twist_full Ns. The tags of the blocks  *)
(*   are ixprod of the two tag sets, the lane set is                         *)
(*   IMAGE INL Ns UNION IMAGE INR Ms of (N,M)sum, and                        *)
(*   rh_reflection_mirror_twist_blocks decodes the two components and        *)
(*   combines them by rh_reflection_mirror_twist_sum_congr.                  *)
(* - RH_REFLECTION_MIRROR_TWIST_TWIST_PAIR: the existential is over          *)
(*   L:(real^2)layout and t:idx->idx->A (values in the carrier on the tags   *)
(*   and the format); RH_REFLECTION_MIRROR_TWIST_TWIST_CONGR takes a         *)
(*   bijection e from Ns onto Ms.                                            *)
(* - The lemmas RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_O, _PLACED_PAGE,      *)
(*   _PACKET_SHIFT and _TWIST_PROD are used only in this file.               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_twist_shuffle.ml";;
needs "RH/rh_reflection_mirror_twist_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The action at the unshared sites of page two.                             *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_action = define
 `(!(sg:N->N) (x:real^2).
      rh_reflection_mirror_twist_action sg ((INL x):real^2+real^2) =
      (\n:N. n)) /\
  (!(sg:N->N) (x:real^2).
      rh_reflection_mirror_twist_action sg ((INR x):real^2+real^2) = sg)`;;

let RH_REFLECTION_MIRROR_TWIST_ACTION_PAGE1 = prove
 (`!(sg:N->N) x.
        rh_reflection_mirror_twist_action sg (rh_reflection_mirror_page1 x) =
        (\n. n)`,
  REWRITE_TAC[rh_reflection_mirror_page1; rh_reflection_mirror_twist_action]);;

let RH_REFLECTION_MIRROR_TWIST_ACTION_PAGE2 = prove
 (`!(S:real^2->bool) (sg:N->N) x.
        rh_reflection_mirror_twist_action sg (rh_reflection_mirror_page2 S x) =
        if x IN S then (\n. n) else sg`,
  ASM_SMT_TAC[rh_reflection_mirror_page2; rh_reflection_mirror_twist_action]);;

(* ------------------------------------------------------------------------- *)
(* Placed payloads, packets and the twist.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_placed = new_definition
 `rh_reflection_mirror_twist_placed (U:(real^2+real^2)layout#(idx->A))
                                    (Ns:N->bool) =
    tr_tensor_layout_map (rh_reflection_mirror_twist_repeated (FST U) Ns)
                         rh_reflection_mirror_fold_pages`;;

let rh_reflection_mirror_twist_packet = new_definition
 `rh_reflection_mirror_twist_packet (k:A ring)
      (U:(real^2+real^2)layout#(idx->A)) (Ns:N->bool) (sg:N->N) =
    rh_reflection_mirror_twist_shuffle k (FST U) Ns (SND U)
      (rh_reflection_mirror_twist_action sg)`;;

let rh_reflection_mirror_twist_twist = new_definition
 `rh_reflection_mirror_twist_twist (k:A ring) (S:real^2->bool) (Ns:N->bool)
      (Is:idx->bool) (pm:idx->N->N) (U:(real^2+real^2)layout#(idx->A)) =
    rh_reflection_mirror_twist_tag_obj k S (\x:real^2. x) Is
      (rh_reflection_mirror_twist_placed U Ns)
      (\i. rh_reflection_mirror_twist_packet k U Ns (pm i))`;;

(* ------------------------------------------------------------------------- *)
(* Codes of permutations, the full permutation list, blocks.                 *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_perm_code = new_definition
 `rh_reflection_mirror_twist_perm_code (Ns:N->bool) (sg:N->N) =
    ixfun Ns (\n. ixfun Ns (\m. if sg n = m then Ixn 1 else Ixn 0))`;;

let rh_reflection_mirror_twist_perms = new_definition
 `rh_reflection_mirror_twist_perms (Ns:N->bool) =
    IMAGE (rh_reflection_mirror_twist_perm_code Ns) {sg:N->N | sg permutes Ns}`;;

let rh_reflection_mirror_twist_full = new_definition
 `rh_reflection_mirror_twist_full (Ns:N->bool) (c:idx) =
    \n:N. if n IN Ns then @m. m IN Ns /\ ixapp Ns (ixapp Ns c n) m = Ixn 1
          else n`;;

let RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES = prove
 (`!(Ns:N->bool) sg s.
        sg permutes Ns ==> rh_reflection_mirror_twist_action sg s permutes Ns`,
  ASM_SMT_TAC[FORALL_SUM_THM; rh_reflection_mirror_twist_action; I_DEF; PERMUTES_I]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_FULL_CODE = prove
 (`!(Ns:N->bool) sg.
        FINITE Ns /\ sg permutes Ns
        ==> rh_reflection_mirror_twist_full Ns
              (rh_reflection_mirror_twist_perm_code Ns sg) = sg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; rh_reflection_mirror_twist_full] THEN
  ASM_SMT_TAC[rh_reflection_mirror_twist_perm_code; TR_BASIC_IXAPP_IXFUN; SELECT_UNIQUE;
    permutes]);;

let RH_REFLECTION_MIRROR_TWIST_PERMS = prove
 (`!Ns:N->bool.
        FINITE Ns
        ==> FINITE (rh_reflection_mirror_twist_perms Ns) /\
            CARD (rh_reflection_mirror_twist_perms Ns) = FACT (CARD Ns) /\
            (!sg. sg permutes Ns
                  ==> rh_reflection_mirror_twist_full Ns
                        (rh_reflection_mirror_twist_perm_code Ns sg) = sg) /\
            (!c. c IN rh_reflection_mirror_twist_perms Ns
                 ==> rh_reflection_mirror_twist_full Ns c permutes Ns /\
                     rh_reflection_mirror_twist_perm_code Ns
                       (rh_reflection_mirror_twist_full Ns c) = c)`,
  ASM_SMT_TAC[rh_reflection_mirror_twist_perms; FINITE_IMAGE; FINITE_PERMUTATIONS; CARD_IMAGE_INJ;
    RH_REFLECTION_MIRROR_TWIST_FORM_FULL_CODE; CARD_PERMUTATIONS; IN_IMAGE]);;

let rh_reflection_mirror_twist_sum_congr = define
 `(!(f:N->N) (g:M->M) n.
      rh_reflection_mirror_twist_sum_congr f g ((INL n):N+M) = INL (f n)) /\
  (!(f:N->N) (g:M->M) m.
      rh_reflection_mirror_twist_sum_congr f g ((INR m):N+M) = INR (g m))`;;

let rh_reflection_mirror_twist_blocks = new_definition
 `rh_reflection_mirror_twist_blocks (Ns:N->bool) (Ms:M->bool) (z:idx) =
    rh_reflection_mirror_twist_sum_congr
      (rh_reflection_mirror_twist_full Ns (ixfst z))
      (rh_reflection_mirror_twist_full Ms (ixsnd z))`;;

(* ------------------------------------------------------------------------- *)
(* The twist calculus.                                                       *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN = prove
 (`!(k:A ring) (U:(real^2+real^2)layout#(idx->A)) (Ns:N->bool) sg x.
        rh_reflection_mirror_twist_packet k U Ns sg x IN ring_carrier k`,
  REWRITE_TAC[rh_reflection_mirror_twist_packet; rh_reflection_mirror_twist_shuffle;
              RING_PRODUCT]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_NE = prove
 (`!(k:A ring) (S:real^2->bool) (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (U:(real^2+real^2)layout#(idx->A)).
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Ns /\
        FINITE Is /\ ~(Is = {}) /\ (!i. i IN Is ==> pm i permutes Ns) /\
        tr_schanuel_tensor_price_raw k U /\
        tr_tensor_layout_supp (FST U) SUBSET rh_reflection_mirror_pages S /\
        ~(tr_schanuel_tensor_price_raw_obj k U =
          tr_schanuel_tensor_price_obj_zero k)
        ==> ~(rh_reflection_mirror_twist_twist k S Ns Is pm U =
              tr_schanuel_tensor_price_obj_zero k)`,
  REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_twist; RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_NE;
    RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN] THEN
  FIRST_X_ASSUM(MP_TAC o check (let tm = `~(x:idx->bool = {})` in fun th -> is_neg(concl th) &&
     can (term_match [] tm) (concl th))) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `i:idx`) THEN
  MP_TAC(ISPECL [`k:A ring`; `FST (U:(real^2+real^2)layout#(idx->A))`; `Ns:N->bool`;
    `SND (U:(real^2+real^2)layout#(idx->A))`;
    `rh_reflection_mirror_twist_action ((pm:idx->N->N) i)`]
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_NE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES; tr_schanuel_tensor_price_raw;
     TR_SCHANUEL_TENSOR_PRICE_RAW_EXISTS_NE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`i:idx`; `x:idx`] THEN
  ASM_REWRITE_TAC[rh_reflection_mirror_twist_placed; TR_TENSOR_LAYOUT_REL_MAP;
                  rh_reflection_mirror_twist_packet]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_RES = prove
 (`!(k:A ring) (S:real^2->bool) (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (U:(real^2+real^2)layout#(idx->A)) V.
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        tr_schanuel_tensor_price_raw k U /\
        tr_tensor_layout_supp (FST U) SUBSET rh_reflection_mirror_pages S /\
        tr_schanuel_tensor_price_raw k V /\
        tr_tensor_layout_supp (FST V) SUBSET rh_reflection_mirror_pages S /\
        tr_schanuel_tensor_price_obj_res k
          (tr_schanuel_tensor_price_raw_obj k U)
          (tr_schanuel_tensor_price_raw_obj k V)
        ==> tr_schanuel_tensor_price_obj_res k
              (rh_reflection_mirror_twist_twist k S Ns Is pm U)
              (rh_reflection_mirror_twist_twist k S Ns Is pm V)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_twist; rh_reflection_mirror_twist_placed;
              rh_reflection_mirror_twist_packet] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_SHUFFLE_RES THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES; tr_schanuel_tensor_price_raw;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_BIJ_ID = prove
 (`!s:idx->bool. BIJ (\x. x) s s`,
  REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_TAG_OBJ_EQ = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is (L:(S)layout) t u.
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> u i x IN ring_carrier k) /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L ==> t i x = u i x)
        ==> rh_reflection_mirror_twist_tag_obj k Bs b Is L t =
            rh_reflection_mirror_twist_tag_obj k Bs b Is L u`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONGR THEN
  EXISTS_TAC `\x:idx. x` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_ID; RH_REFLECTION_MIRROR_TWIST_FORM_BIJ_ID]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_PRODUCT_CONST = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) (Ns:N->bool).
        FINITE Ns /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_product k Ns (\n. x) =
            tr_schanuel_tensor_price_obj_pow k x (CARD Ns)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY; CARD_CLAUSES;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_PI_CONST = prove
 (`!(k:A ring) (V:(S)layout#(idx->A)) (Ns:N->bool).
        FINITE Ns /\ tr_schanuel_tensor_price_raw k V
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_tensor_layout_pi Ns (\n. FST V),
               tr_tensor_tpi k Ns (\n. SND V)) =
            tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_raw_obj k V) (CARD Ns)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Ns:N->bool`; `\n:N. (V:(S)layout#(idx->A))`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw_pi] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_FORM_PRODUCT_CONST THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_POW_ONE = prove
 (`!(k:A ring) n.
        tr_schanuel_tensor_price_obj_pow k
          (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)) n =
        tr_schanuel_tensor_price_obj_one k`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_PLACED_PAGE = prove
 (`!(f:real^2->real^2+real^2) (V:(real^2)layout#(idx->A)) (Ns:N->bool).
        FINITE Ns /\ (!x. rh_reflection_mirror_fold_pages (f x) = x)
        ==> rh_reflection_mirror_twist_placed
              (tr_schanuel_tensor_price_raw_map f V) Ns =
            rh_reflection_mirror_twist_repeated (FST V) Ns`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_placed; rh_reflection_mirror_twist_repeated;
    tr_schanuel_tensor_price_raw_map; TR_TENSOR_LAYOUT_MAP_PI;
    GSYM(CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_MAP_COMP)); TR_TENSOR_LAYOUT_MAP_ID]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_TPI_IN = prove
 (`!(k:A ring) (J:B->bool) (TT:B->idx->A) x.
        tr_tensor_tpi k J TT x IN ring_carrier k`,
  REWRITE_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_PAGE1 = prove
 (`!(k:A ring) (V:(real^2)layout#(idx->A)) (Ns:N->bool) sg x.
        FINITE Ns /\ sg permutes Ns /\ tr_schanuel_tensor_price_raw k V /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated (FST V) Ns)
        ==> rh_reflection_mirror_twist_packet k
              (tr_schanuel_tensor_price_raw_map rh_reflection_mirror_page1 V) Ns sg x =
            tr_tensor_tpi k Ns (\n. SND V) x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_packet; tr_schanuel_tensor_price_raw_map;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_MAP; RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES;
    RH_REFLECTION_MIRROR_TWIST_ACTION_PAGE1] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_CONST; I_DEF; PERMUTES_I;
    tr_schanuel_tensor_price_raw]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_ONE = prove
 (`!(k:A ring) (S:real^2->bool) (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N).
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\
        (!i. i IN Is ==> pm i permutes Ns)
        ==> rh_reflection_mirror_twist_twist k S Ns Is pm
              (tr_schanuel_tensor_price_raw_one k) =
            tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_label k S (\x:real^2. x) Is)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_reflection_mirror_page1`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_ONE) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_twist; RH_REFLECTION_MIRROR_TWIST_FORM_PLACED_PAGE;
    RH_REFLECTION_MIRROR_FOLD_PAGE1] THEN
  TRANS_TAC EQ_TRANS
   `rh_reflection_mirror_twist_tag_obj k S (\x:real^2. x) Is
      (rh_reflection_mirror_twist_repeated
         (FST (tr_schanuel_tensor_price_raw_one k:(real^2)layout#(idx->A))) Ns)
      (\i. tr_tensor_tpi k (Ns:N->bool)
             (\n. SND (tr_schanuel_tensor_price_raw_one k:(real^2)layout#(idx->A))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_TAG_OBJ_EQ; RH_REFLECTION_MIRROR_TWIST_FORM_TPI_IN;
     RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_PAGE1; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONST; RH_REFLECTION_MIRROR_TWIST_FORM_TPI_IN;
    rh_reflection_mirror_twist_repeated; RH_REFLECTION_MIRROR_TWIST_FORM_PI_CONST;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_OBJ;
    RH_REFLECTION_MIRROR_TWIST_FORM_POW_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_TWIST_PROD = prove
 (`!(k:A ring) (S:real^2->bool) (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (U:(real^2+real^2)layout#(idx->A)) V.
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        tr_schanuel_tensor_price_raw k U /\ tr_schanuel_tensor_price_raw k V
        ==> rh_reflection_mirror_twist_twist k S Ns Is pm
              (tr_schanuel_tensor_price_raw_prod k U V) =
            rh_reflection_mirror_twist_tag_obj k S (\x:real^2. x) Is
              (tr_tensor_layout_prod (rh_reflection_mirror_twist_placed U Ns)
                                     (rh_reflection_mirror_twist_placed V Ns))
              (\i. tr_tensor_tmul k
                     (rh_reflection_mirror_twist_packet k U Ns (pm i))
                     (rh_reflection_mirror_twist_packet k V Ns (pm i)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_twist; rh_reflection_mirror_twist_placed;
              rh_reflection_mirror_twist_packet; tr_schanuel_tensor_price_raw_prod] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_SHUFFLE_PROD THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES; tr_schanuel_tensor_price_raw]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_TMUL_IN = prove
 (`!(k:A ring) (U:(real^2+real^2)layout#(idx->A)) V (Ns:N->bool) sg sg' z.
        tr_tensor_tmul k (rh_reflection_mirror_twist_packet k U Ns sg)
                         (rh_reflection_mirror_twist_packet k V Ns sg') z IN
        ring_carrier k`,
  ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL; RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_FACTOR1 = prove
 (`!(k:A ring) (S:real^2->bool) (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (U:(real^2+real^2)layout#(idx->A)) (V:(real^2)layout#(idx->A)).
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        tr_schanuel_tensor_price_raw k U /\
        tr_tensor_layout_supp (FST U) SUBSET rh_reflection_mirror_pages S /\
        tr_schanuel_tensor_price_raw k V
        ==> rh_reflection_mirror_twist_twist k S Ns Is pm
              (tr_schanuel_tensor_price_raw_prod k U
                 (tr_schanuel_tensor_price_raw_map rh_reflection_mirror_page1 V)) =
            tr_schanuel_tensor_price_obj_mul k
              (rh_reflection_mirror_twist_twist k S Ns Is pm U)
              (tr_schanuel_tensor_price_obj_pow k
                 (tr_schanuel_tensor_price_raw_obj k V) (CARD Ns))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_TWIST_PROD; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW;
    RH_REFLECTION_MIRROR_TWIST_FORM_PLACED_PAGE; RH_REFLECTION_MIRROR_FOLD_PAGE1] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_TAG_OBJ_EQ; TR_TENSOR_TMUL_APPLY; RING_MUL;
    RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN; RH_REFLECTION_MIRROR_TWIST_FORM_TPI_IN;
    TR_TENSOR_LAYOUT_REL_PROD; RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_PAGE1;
    TR_BASIC_IXPROD_FST_SND; RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_FACTOR;
    rh_reflection_mirror_twist_twist; rh_reflection_mirror_twist_repeated;
    RH_REFLECTION_MIRROR_TWIST_FORM_PI_CONST]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_BIJ_PAIR = prove
 (`!(f:idx->idx) A B.
        BIJ f B B
        ==> BIJ (\z. ixpair (ixfst z) (f (ixsnd z))) (ixprod A B) (ixprod A B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
              TR_BASIC_EXISTS_IN_IXPROD; TR_BASIC_IXPAIR;
              TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ASM_MESON_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_FACTOR2 = prove
 (`!(k:A ring) (S:real^2->bool) (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (U:(real^2+real^2)layout#(idx->A)) (V:(real^2)layout#(idx->A)).
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        tr_schanuel_tensor_price_raw k U /\
        tr_tensor_layout_supp (FST U) SUBSET rh_reflection_mirror_pages S /\
        tr_schanuel_tensor_price_raw k V
        ==> rh_reflection_mirror_twist_twist k S Ns Is pm
              (tr_schanuel_tensor_price_raw_prod k U
                 (tr_schanuel_tensor_price_raw_map
                    (rh_reflection_mirror_page2 S) V)) =
            tr_schanuel_tensor_price_obj_mul k
              (rh_reflection_mirror_twist_twist k S Ns Is pm U)
              (tr_schanuel_tensor_price_obj_pow k
                 (tr_schanuel_tensor_price_raw_obj k V) (CARD Ns))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_TWIST_PROD; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW;
    RH_REFLECTION_MIRROR_TWIST_FORM_PLACED_PAGE; RH_REFLECTION_MIRROR_FOLD_PAGE2;
    GSYM RH_REFLECTION_MIRROR_TWIST_FORM_PI_CONST] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [rh_reflection_mirror_twist_twist] THEN
  ASM_SIMP_TAC[GSYM RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_FACTOR;
    RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN; RH_REFLECTION_MIRROR_TWIST_FORM_TPI_IN;
    GSYM rh_reflection_mirror_twist_repeated] THEN
  CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN
   `!r. r IN ixpi S (\c:real^2. Is)
        ==> !s. (if s IN S then (pm:idx->N->N) (ixapp S r s) else (\n:N. n))
                permutes Ns`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; I_DEF; PERMUTES_I];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONTROL THEN
  EXISTS_TAC
   `\r z. ixpair (ixfst z)
            (rh_reflection_mirror_twist_pull_lanes (FST (V:(real^2)layout#(idx->A)))
               (Ns:N->bool)
               (\s. if s IN S then (pm:idx->N->N) (ixapp S r s) else (\n:N. n))
               (ixsnd z))` THEN
  ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL; RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN;
    RH_REFLECTION_MIRROR_TWIST_FORM_TPI_IN] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_BIJ_PAIR; RH_REFLECTION_MIRROR_TWIST_PULL_EQUIV;
      ETA_AX];
    ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXPAIR_IN_IXPROD;
      RH_REFLECTION_MIRROR_TWIST_PULL_IN; RH_REFLECTION_MIRROR_TWIST_PULL_RELATED];
    REPEAT GEN_TAC THEN STRIP_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
      ABBREV_TAC `y = ixsnd x` THEN
      ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN] THEN
      SUBGOAL_THEN `(pm:idx->N->N) i permutes Ns` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[rh_reflection_mirror_twist_packet; tr_schanuel_tensor_price_raw_map] THEN
      SUBGOAL_THEN
       `!s:real^2. (if s IN S then (pm:idx->N->N) i else (\n:N. n)) permutes Ns /\
            (if s IN S then (\n:N. n) else pm i) permutes Ns`
      ASSUME_TAC THENL
       [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM I_DEF; PERMUTES_I];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_MAP;
                   RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES;
                   RH_REFLECTION_MIRROR_TWIST_PULL_IN] THEN
      REWRITE_TAC[RH_REFLECTION_MIRROR_TWIST_ACTION_PAGE2] THEN
    ASM_SIMP_TAC[GSYM RH_REFLECTION_MIRROR_TWIST_SHUFFLE_SHIFT] THEN
      SUBGOAL_THEN
       `(\s:real^2. (if s IN S then (pm:idx->N->N) i else (\n:N. n)) o
                    (if s IN S then (\n:N. n) else pm i)) = (\s. pm i)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[FUN_EQ_THM; o_THM];
        ALL_TAC] THEN
      ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_CONST; tr_schanuel_tensor_price_raw]]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_O = prove
 (`!(sg:N->N) tau.
        rh_reflection_mirror_twist_action (sg o tau) =
        (\s. rh_reflection_mirror_twist_action sg s o
             rh_reflection_mirror_twist_action tau s)`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; rh_reflection_mirror_twist_action;
              o_THM]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_SHIFT = prove
 (`!(k:A ring) (V:(real^2+real^2)layout#(idx->A)) (Ns:N->bool) sg tau z.
        FINITE Ns /\ sg permutes Ns /\ tau permutes Ns /\
        z IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated (FST V) Ns)
        ==> rh_reflection_mirror_twist_packet k V Ns (sg o tau) z =
            rh_reflection_mirror_twist_packet k V Ns tau
              (rh_reflection_mirror_twist_pull_lanes (FST V) Ns
                 (rh_reflection_mirror_twist_action sg) z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_packet; RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_O] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_SHUFFLE_SHIFT THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_CODE_IN = prove
 (`!(Ns:N->bool) sg.
        sg permutes Ns
        ==> rh_reflection_mirror_twist_perm_code Ns sg IN
            rh_reflection_mirror_twist_perms Ns`,
  REWRITE_TAC[rh_reflection_mirror_twist_perms; IN_IMAGE; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_PAIR = prove
 (`!(k:A ring) (S:real^2->bool) (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (U:(real^2+real^2)layout#(idx->A)) V.
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        tr_schanuel_tensor_price_raw k U /\
        tr_tensor_layout_supp (FST U) SUBSET rh_reflection_mirror_pages S /\
        tr_schanuel_tensor_price_raw k V /\
        tr_tensor_layout_supp (FST V) SUBSET rh_reflection_mirror_pages S
        ==> ?(L:(real^2)layout) (t:idx->idx->A).
              (!c x. c IN rh_reflection_mirror_twist_perms Ns /\
                     x IN tr_tensor_layout_fmt L
                     ==> t c x IN ring_carrier k) /\
              tr_schanuel_tensor_price_obj_mul k
                (rh_reflection_mirror_twist_twist k S Ns Is pm U)
                (rh_reflection_mirror_twist_twist k S Ns
                   (rh_reflection_mirror_twist_perms Ns)
                   (rh_reflection_mirror_twist_full Ns) V) =
              rh_reflection_mirror_twist_tag_obj k S (\x:real^2. x)
                (rh_reflection_mirror_twist_perms Ns) L t /\
              (!c. c IN rh_reflection_mirror_twist_perms Ns
                   ==> tr_schanuel_tensor_price_raw_obj k (L,t c) =
                       rh_reflection_mirror_twist_twist k S Ns Is pm
                         (tr_schanuel_tensor_price_raw_prod k U V))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_PERMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_prod
       (tr_tensor_layout_prod
          (rh_reflection_mirror_twist_placed (U:(real^2+real^2)layout#(idx->A))
             (Ns:N->bool))
          (rh_reflection_mirror_twist_placed (V:(real^2+real^2)layout#(idx->A)) Ns))
       (tr_tensor_layout_shared (S:real^2->bool) (\x:real^2. x) Is)`;
    `\c. rh_reflection_mirror_twist_tag (k:A ring) (S:real^2->bool) Is
           (\i. tr_tensor_tmul k
                  (rh_reflection_mirror_twist_packet k U (Ns:N->bool) ((pm:idx->N->N) i))
                  (rh_reflection_mirror_twist_packet k V Ns
                     (rh_reflection_mirror_twist_full Ns c o pm i)))`] THEN
  REWRITE_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_IN] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_reflection_mirror_twist_twist; GSYM RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_PROD;
      GSYM RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_GROUP; RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN;
      RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_TMUL_IN] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `\x:real^2. x`;
        `ixprod (rh_reflection_mirror_twist_perms (Ns:N->bool)) Is`;
        `ixprod Is (rh_reflection_mirror_twist_perms (Ns:N->bool))`;
        `tr_tensor_layout_prod
           (rh_reflection_mirror_twist_placed (U:(real^2+real^2)layout#(idx->A))
              (Ns:N->bool))
           (rh_reflection_mirror_twist_placed (V:(real^2+real^2)layout#(idx->A)) Ns)`;
        `\ij. tr_tensor_tmul k
                (rh_reflection_mirror_twist_packet k (U:(real^2+real^2)layout#(idx->A))
                   (Ns:N->bool) ((pm:idx->N->N) (ixfst ij)))
                (rh_reflection_mirror_twist_packet k (V:(real^2+real^2)layout#(idx->A))
                   Ns (rh_reflection_mirror_twist_full Ns (ixsnd ij)))`;
        `\ci. ixpair (ixsnd ci)
                (rh_reflection_mirror_twist_perm_code (Ns:N->bool)
                   (rh_reflection_mirror_twist_full Ns (ixfst ci) o
                    (pm:idx->N->N) (ixsnd ci)))`]
        RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_REINDEX) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_TMUL_IN] THEN
        MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
        EXISTS_TAC
         `\ij. ixpair
                 (rh_reflection_mirror_twist_perm_code (Ns:N->bool)
                    (rh_reflection_mirror_twist_full Ns (ixsnd ij) o
                     inverse ((pm:idx->N->N) (ixfst ij))))
                 (ixfst ij)` THEN
        REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
                    TR_BASIC_IXPAIR_IN_IXPROD] THEN
        ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_CODE_IN; PERMUTES_COMPOSE; PERMUTES_INVERSE;
          o_ASSOC; PERMUTES_INVERSES_o; I_O_ID];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_TAG_OBJ_EQ; TR_BASIC_FINITE_IXPROD;
      RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_TMUL_IN; TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXPAIR;
      PERMUTES_COMPOSE];
    X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM rh_reflection_mirror_twist_tag_obj;
        RH_REFLECTION_MIRROR_TWIST_FORM_TWIST_PROD] THEN
      MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONGR THEN
      EXISTS_TAC
       `\z. ixpair (ixfst z)
              (rh_reflection_mirror_twist_pull_lanes
                 (FST (V:(real^2+real^2)layout#(idx->A))) (Ns:N->bool)
                 (rh_reflection_mirror_twist_action
                    (rh_reflection_mirror_twist_full Ns c)) (ixsnd z))` THEN
      ASM_REWRITE_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_TMUL_IN] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD] THEN
        MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_FORM_BIJ_PAIR THEN
        ASM_SIMP_TAC[rh_reflection_mirror_twist_placed; TR_TENSOR_LAYOUT_REL_MAP;
          RH_REFLECTION_MIRROR_TWIST_PULL_EQUIV; ETA_AX;
          RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES];
        MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
        REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST] THEN
        MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
        ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_SND; rh_reflection_mirror_twist_placed;
          TR_TENSOR_LAYOUT_LOCAL_MAP; RH_REFLECTION_MIRROR_TWIST_PULL_LOCAL;
          RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES];
        ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY; RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_SHIFT;
          TR_TENSOR_LAYOUT_REL_PROD;
          rh_reflection_mirror_twist_placed; TR_TENSOR_LAYOUT_REL_MAP; TR_BASIC_IXPROD_FST_SND]]]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_BIJ_INV = prove
 (`!(e:N->M) Ns Ms.
        BIJ e Ns Ms
        ==> ?e'. (!n. n IN Ns ==> e n IN Ms /\ e' (e n) = n) /\
                 (!m. m IN Ms ==> e' m IN Ns /\ e (e' m) = m)`,
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_CONJ_PERM = prove
 (`!(e:N->M) e' (Ns:N->bool) (Ms:M->bool) sg.
        (!n. n IN Ns ==> e n IN Ms /\ e' (e n) = n) /\
        (!m. m IN Ms ==> e' m IN Ns /\ e (e' m) = m) /\
        sg permutes Ns
        ==> (\m. if m IN Ms then e (sg (e' m)) else m) permutes Ms`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
  EXISTS_TAC `\m. if m IN Ms then (e:N->M) (inverse sg ((e':M->N) m)) else m` THEN
  ASM_SMT_TAC[PERMUTES_INVERSES; PERMUTES_IN_IMAGE]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_CONJ = prove
 (`!(k:A ring) (U:(real^2+real^2)layout#(idx->A)) (Ns:N->bool) (Ms:M->bool)
    (e:N->M) e' sg x.
        FINITE Ns /\ FINITE Ms /\
        (!n. n IN Ns ==> e n IN Ms /\ e' (e n) = n) /\
        (!m. m IN Ms ==> e' m IN Ns /\ e (e' m) = m) /\
        sg permutes Ns /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated (FST U) Ms)
        ==> rh_reflection_mirror_twist_packet k U Ms
              (\m. if m IN Ms then e (sg (e' m)) else m) x =
            rh_reflection_mirror_twist_packet k U Ns sg
              (ixfun Ns (\n. ixapp Ms x (e n)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\m. if m IN Ms then (e:N->M) (sg ((e':M->N) m)) else m) permutes Ms`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_CONJ_PERM];
    ALL_TAC] THEN
  REWRITE_TAC[rh_reflection_mirror_twist_packet; rh_reflection_mirror_twist_shuffle] THEN
  SUBGOAL_THEN `Ms = IMAGE (e:N->M) Ns`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `n:N` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_PULL_INTERTWINE THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES; FORALL_SUM_THM;
    rh_reflection_mirror_twist_action]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_CONJ_BACK = prove
 (`!(e:N->M) e' (Ns:N->bool) (Ms:M->bool) sg.
        (!n. n IN Ns ==> e n IN Ms /\ e' (e n) = n) /\
        (!m. m IN Ms ==> e' m IN Ns /\ e (e' m) = m) /\
        sg permutes Ns
        ==> (\n. if n IN Ns
                 then e' ((\m. if m IN Ms then e (sg (e' m)) else m) (e n))
                 else n) = sg`,
  ASM_SMT_TAC[permutes]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_CONGR = prove
 (`!(k:A ring) (S:real^2->bool) (Ns:N->bool) (Ms:M->bool) (e:N->M)
    (U:(real^2+real^2)layout#(idx->A)).
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Ns /\ BIJ e Ns Ms /\
        tr_schanuel_tensor_price_raw k U /\
        tr_tensor_layout_supp (FST U) SUBSET rh_reflection_mirror_pages S
        ==> rh_reflection_mirror_twist_twist k S Ns
              (rh_reflection_mirror_twist_perms Ns)
              (rh_reflection_mirror_twist_full Ns) U =
            rh_reflection_mirror_twist_twist k S Ms
              (rh_reflection_mirror_twist_perms Ms)
              (rh_reflection_mirror_twist_full Ms) U`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e':M->N` STRIP_ASSUME_TAC o
    MATCH_MP RH_REFLECTION_MIRROR_TWIST_FORM_BIJ_INV) THEN
  SUBGOAL_THEN `FINITE (Ms:M->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `Ms = IMAGE (e:N->M) Ns` SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_PERMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `Ms:M->bool` RH_REFLECTION_MIRROR_TWIST_PERMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!c. c IN rh_reflection_mirror_twist_perms Ns
         ==> rh_reflection_mirror_twist_full Ns c permutes Ns /\
             (\m. if m IN Ms then (e:N->M) (rh_reflection_mirror_twist_full Ns c
                                              ((e':M->N) m)) else m) permutes Ms) /\
    (!d. d IN rh_reflection_mirror_twist_perms Ms
         ==> rh_reflection_mirror_twist_full Ms d permutes Ms /\
             (\n. if n IN Ns then (e':M->N) (rh_reflection_mirror_twist_full Ms d
                                              ((e:N->M) n)) else n) permutes Ns)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_FORM_CONJ_PERM THENL
     [EXISTS_TAC `Ns:N->bool` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `Ms:M->bool` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[rh_reflection_mirror_twist_twist] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `\x:real^2. x`;
    `rh_reflection_mirror_twist_perms (Ns:N->bool)`;
    `rh_reflection_mirror_twist_perms (Ms:M->bool)`;
    `rh_reflection_mirror_twist_placed (U:(real^2+real^2)layout#(idx->A)) (Ms:M->bool)`;
    `\i. rh_reflection_mirror_twist_packet (k:A ring) (U:(real^2+real^2)layout#(idx->A))
           (Ms:M->bool) (rh_reflection_mirror_twist_full Ms i)`;
    `\c. rh_reflection_mirror_twist_perm_code (Ms:M->bool)
           (\m. if m IN Ms then (e:N->M)
                  (rh_reflection_mirror_twist_full (Ns:N->bool) c ((e':M->N) m))
                else m)`]
    RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_REINDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN] THEN
    MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
    EXISTS_TAC
     `\d. rh_reflection_mirror_twist_perm_code (Ns:N->bool)
            (\n. if n IN Ns then (e':M->N)
                   (rh_reflection_mirror_twist_full (Ms:M->bool) d ((e:N->M) n))
                 else n)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `c:idx` THEN DISCH_TAC THENL
     [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_FORM_CODE_IN THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_FORM_CODE_IN THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`e:N->M`; `e':M->N`; `Ns:N->bool`; `Ms:M->bool`;
                     `rh_reflection_mirror_twist_full (Ns:N->bool) c`]
        RH_REFLECTION_MIRROR_TWIST_FORM_CONJ_BACK) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`e':M->N`; `e:N->M`; `Ms:M->bool`; `Ns:N->bool`;
                     `rh_reflection_mirror_twist_full (Ms:M->bool) c`]
        RH_REFLECTION_MIRROR_TWIST_FORM_CONJ_BACK) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONGR THEN
  EXISTS_TAC `\x. ixfun (Ns:N->bool) (\n. ixapp (Ms:M->bool) x ((e:N->M) n))` THEN
  ASM_REWRITE_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_reflection_mirror_twist_placed; rh_reflection_mirror_twist_repeated;
      TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_REL_PI] THEN
    MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
    EXISTS_TAC `\y. ixfun (Ms:M->bool) (\m. ixapp (Ns:N->bool) y ((e':M->N) m))` THEN
    ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_IXAPP;
      TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN];
    REWRITE_TAC[rh_reflection_mirror_twist_placed; rh_reflection_mirror_twist_repeated] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_MAP THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_PI; TR_TENSOR_LAYOUT_LOCAL_EVAL];
    MAP_EVERY X_GEN_TAC [`c:idx`; `x:idx`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_CONJ THEN
    ASM_SMT_TAC[rh_reflection_mirror_twist_placed; TR_TENSOR_LAYOUT_REL_MAP]]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_SUM_CONGR_PERMUTES = prove
 (`!(Ns:N->bool) (Ms:M->bool) sg tu.
        sg permutes Ns /\ tu permutes Ms
        ==> rh_reflection_mirror_twist_sum_congr sg tu permutes
            (IMAGE INL Ns UNION IMAGE INR Ms)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
  EXISTS_TAC `rh_reflection_mirror_twist_sum_congr (inverse (sg:N->N))
                (inverse (tu:M->M))` THEN
  REWRITE_TAC[FORALL_SUM_THM; rh_reflection_mirror_twist_sum_congr; IN_UNION;
              IN_IMAGE; injectivity "sum"; distinctness "sum"; UNWIND_THM1] THEN
  ASM_SMT_TAC[PERMUTES_INVERSES; permutes]);;

let RH_REFLECTION_MIRROR_TWIST_FORM_SUM_TEST = prove
 (`(!a:N. (?n:N. (INL a:N+M) = INL n) <=> T) /\
   (!b:M. (?n:N. (INR b:N+M) = INL n) <=> F)`,
  REWRITE_TAC[injectivity "sum"; distinctness "sum"] THEN MESON_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_BLOCKS = prove
 (`!(k:A ring) (S:real^2->bool) (Ns:N->bool) (Ms:M->bool)
    (U:(real^2+real^2)layout#(idx->A)).
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Ms /\
        tr_schanuel_tensor_price_raw k U /\
        tr_tensor_layout_supp (FST U) SUBSET rh_reflection_mirror_pages S
        ==> rh_reflection_mirror_twist_twist k S
              (IMAGE INL Ns UNION IMAGE INR Ms)
              (ixprod (rh_reflection_mirror_twist_perms Ns)
                      (rh_reflection_mirror_twist_perms Ms))
              (rh_reflection_mirror_twist_blocks Ns Ms) U =
            tr_schanuel_tensor_price_obj_mul k
              (rh_reflection_mirror_twist_twist k S Ns
                 (rh_reflection_mirror_twist_perms Ns)
                 (rh_reflection_mirror_twist_full Ns) U)
              (rh_reflection_mirror_twist_twist k S Ms
                 (rh_reflection_mirror_twist_perms Ms)
                 (rh_reflection_mirror_twist_full Ms) U)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_PERMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `Ms:M->bool` RH_REFLECTION_MIRROR_TWIST_PERMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `NM = IMAGE INL (Ns:N->bool) UNION IMAGE INR (Ms:M->bool)` THEN
  SUBGOAL_THEN `FINITE (NM:(N+M)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "NM" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_twist; GSYM RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_PROD;
    RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN] THEN
  SUBGOAL_THEN `(!n. (INL n:N+M) IN NM <=> n IN Ns) /\
                (!m. (INR m:N+M) IN NM <=> m IN Ms)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ixprod (rh_reflection_mirror_twist_perms Ns)
                    (rh_reflection_mirror_twist_perms Ms)
        ==> rh_reflection_mirror_twist_full Ns (ixfst z) permutes (Ns:N->bool) /\
            rh_reflection_mirror_twist_full Ms (ixsnd z) permutes (Ms:M->bool) /\
            rh_reflection_mirror_twist_blocks Ns Ms z permutes NM`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; rh_reflection_mirror_twist_blocks;
     RH_REFLECTION_MIRROR_TWIST_FORM_SUM_CONGR_PERMUTES];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONGR THEN
  EXISTS_TAC
   `\x. ixpair (ixfun (Ns:N->bool) (\n. ixapp (NM:(N+M)->bool) x (INL n)))
               (ixfun (Ms:M->bool) (\m. ixapp NM x (INR m)))` THEN
  ASM_REWRITE_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD];
    ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL; RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN];
    ASM_SIMP_TAC[rh_reflection_mirror_twist_placed; rh_reflection_mirror_twist_repeated;
      TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI] THEN
      ABBREV_TAC `Fm = tr_tensor_layout_fmt (FST (U:(real^2+real^2)layout#(idx->A)))` THEN
      MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
      EXISTS_TAC
       `\y. ixfun (NM:(N+M)->bool)
              (\l. if (?n:N. l = INL n) then ixapp (Ns:N->bool) (ixfst y) (OUTL l)
                   else ixapp (Ms:M->bool) (ixsnd y) (OUTR l))` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THENL
       [ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IN_IXPI];
        ASM_SIMP_TAC[TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXFUN_IN_IXPI; FORALL_SUM_THM;
          RH_REFLECTION_MIRROR_TWIST_FORM_SUM_TEST; OUTL; OUTR;
          TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
        REWRITE_TAC[TR_BASIC_IXPAIR] THEN
        FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
          [SYM(MATCH_MP TR_BASIC_IXFUN_IXAPP
                 (CONJ (ASSUME `FINITE (NM:(N+M)->bool)`) th))]) THEN
        ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FORALL_SUM_THM; RH_REFLECTION_MIRROR_TWIST_FORM_SUM_TEST;
          OUTL; OUTR; TR_BASIC_IXAPP_IXFUN];
        ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_IXAPP;
          TR_BASIC_IXFUN_EQ;
          TR_BASIC_IXAPP_IXFUN; OUTL; OUTR]];
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
      ASM_SIMP_TAC[rh_reflection_mirror_twist_placed; rh_reflection_mirror_twist_repeated;
        TR_TENSOR_LAYOUT_LOCAL_MAP; TR_TENSOR_LAYOUT_LOCAL_PI; TR_TENSOR_LAYOUT_LOCAL_EVAL];
    MAP_EVERY X_GEN_TAC [`z:idx`; `x:idx`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `rh_reflection_mirror_twist_full Ns (ixfst z) permutes (Ns:N->bool) /\
        rh_reflection_mirror_twist_full Ms (ixsnd z) permutes (Ms:M->bool) /\
        rh_reflection_mirror_twist_blocks Ns Ms z permutes (NM:(N+M)->bool)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `x IN tr_tensor_layout_fmt
               (rh_reflection_mirror_twist_repeated
                  (FST (U:(real^2+real^2)layout#(idx->A))) (NM:(N+M)->bool))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[rh_reflection_mirror_twist_placed; TR_TENSOR_LAYOUT_REL_MAP];
        ALL_TAC] THEN
      UNDISCH_TAC `rh_reflection_mirror_twist_blocks Ns Ms z permutes (NM:(N+M)->bool)` THEN
      REWRITE_TAC[rh_reflection_mirror_twist_blocks] THEN
      ABBREV_TAC `sg = rh_reflection_mirror_twist_full (Ns:N->bool) (ixfst z)` THEN
      ABBREV_TAC `tu = rh_reflection_mirror_twist_full (Ms:M->bool) (ixsnd z)` THEN
      DISCH_TAC THEN
      REWRITE_TAC[TR_TENSOR_TMUL_APPLY; rh_reflection_mirror_twist_packet;
        rh_reflection_mirror_twist_shuffle] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
        [SYM th]) THEN
    W(MP_TAC o PART_MATCH (lhs o rand) RING_PRODUCT_UNION o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE];
        DISCH_THEN SUBST1_TAC] THEN
      BINOP_TAC THEN
      (SIMP_TAC[RING_PRODUCT_IMAGE; injectivity "sum"] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_PULL_INTERTWINE THEN
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES; FORALL_SUM_THM;
        rh_reflection_mirror_twist_action; rh_reflection_mirror_twist_sum_congr])]);;
