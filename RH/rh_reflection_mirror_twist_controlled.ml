(* ========================================================================= *)
(* Controlled vector tensors (a payload vector at the tip indexed by a tag   *)
(* copied on the controls, a special tagged tensor), their powers (vector    *)
(* entries indexed by words of tags, tag words copied on the controls),      *)
(* blocks of word lists, the type fibers of words, and the selection of a    *)
(* word type retaining nearly the full price.                                *)
(*                                                                           *)
(*   rh_reflection_mirror_twist_cv k S Is X v        the controlled vector   *)
(*   rh_reflection_mirror_twist_expand k Ns v w      v expanded along w      *)
(*   rh_reflection_mirror_twist_blocks_list As w     the blocks of a list w  *)
(*   rh_reflection_mirror_twist_words_of Is n tt     the words of type tt    *)
(*   rh_reflection_mirror_twist_cv_type k S Is X v n tt  the controlled      *)
(*                                                   vector of these words   *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_twist_tag.ml,                           *)
(* RH/rh_reflection_mirror_twist_form.ml,                                    *)
(* RH/rh_reflection_mirror_twist_tag_price.ml,                               *)
(* Tensor/tr_tensor_price_sums.ml).                                          *)
(* - Coefficients are a ring k:A ring with field k. The control set S is a   *)
(*   finite set of real^2; that it is not empty is ~(S = {}); the site map   *)
(*   on S is (\x. x).                                                        *)
(* - The tags are a finite set Is of idx and the payload format is a finite  *)
(*   set X of idx; the vector is v:idx->idx->A, with values in the carrier   *)
(*   on Is and X (a hypothesis where needed). The layout is                  *)
(*   tr_tensor_layout_atom rh_reflection_mirror_tip X. So                    *)
(*   rh_reflection_mirror_twist_cv k S Is X v is                             *)
(*   rh_reflection_mirror_twist_tag_obj k S (\x. x) Is                       *)
(*   (tr_tensor_layout_atom rh_reflection_mirror_tip X) v.                   *)
(* - rh_reflection_mirror_twist_expand: the lanes are a finite set           *)
(*   Ns:N->bool of any type; a list of words is w:idx->N->idx, indexed by a  *)
(*   set of tag codes in idx (w c n is the letter of the word c at the lane  *)
(*   n); rh_reflection_mirror_twist_expand k Ns v w c is the tensor          *)
(*   tr_tensor_tpi k Ns (\n. v (w c n)) on the format ixpi Ns (\n. X). The   *)
(*   list of all words is (\c n. ixapp Ns c n) on the tag codes              *)
(*   ixpi Ns (\n. Is) (RH_REFLECTION_MIRROR_TWIST_CV_POW).                   *)
(* - rh_reflection_mirror_twist_blocks_list: the blocks are a finite set     *)
(*   As:B->bool of any type; the tags are the codes in ixpi As (\a. Cs) (a   *)
(*   code of Cs for every block) and the lanes are the pairs As CROSS Ns of  *)
(*   type B#N.                                                               *)
(* - rh_reflection_mirror_twist_words_of: a word of length n is its code in  *)
(*   ixpow Is n, a type is tt:idx->num (values on Is matter), and that the   *)
(*   word x has the type tt is the equality on Is of tr_tensor_word_type n   *)
(*   of the decoded word (the letters ixapp of x at the numbers below n)     *)
(*   with tt; so rh_reflection_mirror_twist_words_of Is n tt is a set of idx *)
(*   codes and rh_reflection_mirror_twist_cv_type has tags in it, lanes the  *)
(*   numbers below n and payload format ixpow X n; that there is a word of   *)
(*   the type tt is ~(rh_reflection_mirror_twist_words_of Is n tt = {}).     *)
(* - The price is a log price p with tr_schanuel_tensor_price_is_price k p;  *)
(*   the zero object and the powers of objects are                           *)
(*   tr_schanuel_tensor_price_obj_zero k and                                 *)
(*   tr_schanuel_tensor_price_obj_pow k.                                     *)
(* - RH_REFLECTION_MIRROR_TWIST_CV_POW and                                   *)
(*   RH_REFLECTION_MIRROR_TWIST_INHABITED_OF_CV are used only in this file.  *)
(* Auxiliary lemmas: RH_REFLECTION_MIRROR_TWIST_CONTROLLED_ATOM_PI           *)
(*   (an atom on ixpi Ns (\n. X) is the pi layout of atoms), _CV_IN          *)
(*   (controlled vectors are objects), _PRODUCT_CROSS (ring_product over     *)
(*   s CROSS t as an iterated product), _CURRY (the currying bijection of    *)
(*   ixpi (As CROSS Ns) onto ixpi As (\a. ixpi Ns)).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_twist_form.ml";;
needs "Tensor/tr_tensor_price_sums.ml";;
needs "RH/rh_reflection_mirror_twist_tag_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Controlled vectors and their expansions.                                  *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_cv = new_definition
 `rh_reflection_mirror_twist_cv (k:A ring) (S:real^2->bool) (Is:idx->bool)
                                (X:idx->bool) (v:idx->idx->A) =
    rh_reflection_mirror_twist_tag_obj k S (\x:real^2. x) Is
      (tr_tensor_layout_atom rh_reflection_mirror_tip X) v`;;

let rh_reflection_mirror_twist_expand = new_definition
 `rh_reflection_mirror_twist_expand (k:A ring) (Ns:N->bool) (v:idx->idx->A)
                                    (w:idx->N->idx) =
    \c:idx. tr_tensor_tpi k Ns (\n. v (w c n))`;;

let RH_REFLECTION_MIRROR_TWIST_CONTROLLED_ATOM_PI = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) (Is:idx->bool) (s:S) (Ns:C->bool) X
    (t:idx->idx->A).
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\ FINITE Ns /\ FINITE X /\
        (!i x. i IN Is /\ x IN ixpi Ns (\n. X) ==> t i x IN ring_carrier k)
        ==> rh_reflection_mirror_twist_tag_obj k Bs b Is
              (tr_tensor_layout_atom s (ixpi Ns (\n. X))) t =
            rh_reflection_mirror_twist_tag_obj k Bs b Is
              (tr_tensor_layout_pi Ns (\n. tr_tensor_layout_atom s X)) t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONGR THEN
  EXISTS_TAC `\x:idx. x` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_FINITE_IXPI] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[];
    ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_REL_PI;
      TR_BASIC_FINITE_IXPI; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST]]);;

let RH_REFLECTION_MIRROR_TWIST_CONTROLLED_CV_IN = prove
 (`!(k:A ring) (S:real^2->bool) (Is:idx->bool) (X:idx->bool) (v:idx->idx->A).
        rh_reflection_mirror_twist_cv k S Is X v IN tr_schanuel_tensor_price_obj k`,
  REWRITE_TAC[rh_reflection_mirror_twist_cv; rh_reflection_mirror_twist_tag_obj] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw; RH_REFLECTION_MIRROR_TWIST_TAG_IN]);;

let RH_REFLECTION_MIRROR_TWIST_CV_POW = prove
 (`!(k:A ring) (S:real^2->bool) (Is:idx->bool) (X:idx->bool) (v:idx->idx->A)
    (Ns:N->bool).
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Is /\ FINITE X /\
        FINITE Ns /\
        (!i x. i IN Is /\ x IN X ==> v i x IN ring_carrier k)
        ==> rh_reflection_mirror_twist_cv k S (ixpi Ns (\n. Is))
              (ixpi Ns (\n. X))
              (rh_reflection_mirror_twist_expand k Ns v (\c n. ixapp Ns c n)) =
            tr_schanuel_tensor_price_obj_pow k
              (rh_reflection_mirror_twist_cv k S Is X v) (CARD Ns)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_cv; rh_reflection_mirror_twist_expand;
    GSYM RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_POW; TR_TENSOR_LAYOUT_REL_ATOM] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_CONTROLLED_ATOM_PI THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPI; tr_tensor_tpi; RING_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* Blocks of word lists.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_blocks_list = new_definition
 `rh_reflection_mirror_twist_blocks_list (As:B->bool) (w:idx->N->idx) =
    \(c:idx) (an:B#N). w (ixapp As c (FST an)) (SND an)`;;

let RH_REFLECTION_MIRROR_TWIST_CONTROLLED_PRODUCT_CROSS = prove
 (`!(r:A ring) (f:B#C->A) s t.
        FINITE s /\ FINITE t
        ==> ring_product r (s CROSS t) f =
            ring_product r s (\a. ring_product r t (\b. f (a,b)))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [SIMP_TAC[CROSS_EMPTY; RING_PRODUCT_CLAUSES]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `t:C->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `((a:B) INSERT s) CROSS (t:C->bool) =
                IMAGE (\b. (a,b)) t UNION (s CROSS t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_CROSS; IN_UNION; IN_IMAGE; IN_INSERT; FORALL_PAIR_THM;
                PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_PRODUCT_CLAUSES; RING_PRODUCT_UNION; FINITE_IMAGE; FINITE_CROSS; DISJOINT;
    IN_IMAGE; IN_CROSS; RING_PRODUCT; RING_PRODUCT_IMAGE; o_DEF]);;

let RH_REFLECTION_MIRROR_TWIST_CONTROLLED_CURRY = prove
 (`!(As:B->bool) (Ns:N->bool) X.
     FINITE As /\ FINITE Ns
     ==> BIJ (\x. ixfun As (\a. ixfun Ns (\n. ixapp (As CROSS Ns) x (a,n))))
             (ixpi (As CROSS Ns) (\an. X)) (ixpi As (\a. ixpi Ns (\n. X)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
  EXISTS_TAC `\y. ixfun ((As:B->bool) CROSS (Ns:N->bool))
                    (\an. ixapp Ns (ixapp As y (FST an)) (SND an))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; FINITE_CROSS;
     IN_CROSS];
    ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_CROSS; IN_CROSS;
      TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
    ASM_SMT_TAC[TR_BASIC_IXFUN_IXAPP; FINITE_CROSS; TR_BASIC_IXFUN_EQ; IN_CROSS;
      TR_BASIC_IXAPP_IXFUN];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_BASIC_IXPI_EXT THEN
    MAP_EVERY EXISTS_TAC [`As:B->bool`; `\a:B. ixpi (Ns:N->bool) (\n. X)`;
                          `\a:B. ixpi (Ns:N->bool) (\n. X)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI] THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST;
       FINITE_CROSS; IN_CROSS; TR_BASIC_IXFUN_IN_IXPI];
      ALL_TAC] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN] THEN
    MATCH_MP_TAC(INST_TYPE [`:N`,`:B`] TR_BASIC_IXPI_EXT) THEN
    MAP_EVERY EXISTS_TAC [`Ns:N->bool`; `\n:N. (X:idx->bool)`; `\n:N. (X:idx->bool)`] THEN
    ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; FINITE_CROSS; IN_CROSS;
      TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST]]);;

let RH_REFLECTION_MIRROR_TWIST_CV_BLOCKS = prove
 (`!(k:A ring) (S:real^2->bool) (Is:idx->bool) (X:idx->bool) (v:idx->idx->A)
    (Cs:idx->bool) (Ns:N->bool) (As:B->bool) (w:idx->N->idx).
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Is /\ FINITE X /\
        FINITE Cs /\ FINITE Ns /\ FINITE As /\
        (!i x. i IN Is /\ x IN X ==> v i x IN ring_carrier k) /\
        (!c n. c IN Cs /\ n IN Ns ==> w c n IN Is)
        ==> rh_reflection_mirror_twist_cv k S (ixpi As (\a. Cs))
              (ixpi (As CROSS Ns) (\an. X))
              (rh_reflection_mirror_twist_expand k (As CROSS Ns) v
                 (rh_reflection_mirror_twist_blocks_list As w)) =
            tr_schanuel_tensor_price_obj_pow k
              (rh_reflection_mirror_twist_cv k S Cs (ixpi Ns (\n. X))
                 (rh_reflection_mirror_twist_expand k Ns v w))
              (CARD As)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_cv] THEN
  ASM_SIMP_TAC[GSYM RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_POW; rh_reflection_mirror_twist_expand;
    tr_tensor_tpi; RING_PRODUCT] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONGR THEN
  EXISTS_TAC `\x. ixfun (As:B->bool) (\a. ixfun (Ns:N->bool) (\n. ixapp (As CROSS Ns) x (a,n)))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_FINITE_IXPI;
               FINITE_CROSS] THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_CONTROLLED_CURRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT];
    REWRITE_TAC[RING_PRODUCT];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_REL_PI;
      TR_BASIC_FINITE_IXPI; FINITE_CROSS] THEN
    ASM_SMT_TAC[BIJ; INJ; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
    MAP_EVERY X_GEN_TAC [`c:idx`; `x:idx`] THEN STRIP_TAC THEN
    REWRITE_TAC[rh_reflection_mirror_twist_blocks_list] THEN
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_CONTROLLED_PRODUCT_CROSS; RING_PRODUCT_EQ;
      TR_BASIC_IXAPP_IXFUN]]);;

let RH_REFLECTION_MIRROR_TWIST_INHABITED_OF_CV = prove
 (`!(k:A ring) (S:real^2->bool) (Is:idx->bool) (X:idx->bool) (v:idx->idx->A).
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE Is /\ FINITE X /\
        (!i x. i IN Is /\ x IN X ==> v i x IN ring_carrier k) /\
        ~(rh_reflection_mirror_twist_cv k S Is X v =
          tr_schanuel_tensor_price_obj_zero k)
        ==> ~(Is = {})`,
  ASM_SMT_TAC[rh_reflection_mirror_twist_cv; RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_NE]);;

(* ------------------------------------------------------------------------- *)
(* Word types and the selection of a high-price type.                        *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_words_of = new_definition
 `rh_reflection_mirror_twist_words_of (Is:idx->bool) (n:num) (tt:idx->num) =
    {x | x IN ixpow Is n /\
         !i. i IN Is
             ==> tr_tensor_word_type n (\j. ixapp {j:num | j < n} x j) i =
                 tt i}`;;

let rh_reflection_mirror_twist_cv_type = new_definition
 `rh_reflection_mirror_twist_cv_type (k:A ring) (S:real^2->bool)
      (Is:idx->bool) (X:idx->bool) (v:idx->idx->A) (n:num) (tt:idx->num) =
    rh_reflection_mirror_twist_cv k S
      (rh_reflection_mirror_twist_words_of Is n tt) (ixpow X n)
      (rh_reflection_mirror_twist_expand k {j:num | j < n} v
         (\c j. ixapp {j:num | j < n} c j))`;;

let RH_REFLECTION_MIRROR_TWIST_CV_SELECT = prove
 (`!(k:A ring) (S:real^2->bool) (Is:idx->bool) (X:idx->bool) (v:idx->idx->A)
    (p:(real^2)layout#(idx->A)->real) (e:real).
        FINITE S /\ ~(S = {}) /\ FINITE Is /\ FINITE X /\
        (!i x. i IN Is /\ x IN X ==> v i x IN ring_carrier k) /\
        tr_schanuel_tensor_price_is_price k p /\
        ~(rh_reflection_mirror_twist_cv k S Is X v =
          tr_schanuel_tensor_price_obj_zero k) /\
        &0 < e
        ==> ?n tt. 0 < n /\
                   ~(rh_reflection_mirror_twist_words_of Is n tt = {}) /\
                   &n * (p (rh_reflection_mirror_twist_cv k S Is X v) - e) <=
                   p (rh_reflection_mirror_twist_cv_type k S Is X v n tt)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ABBREV_TAC `W = abs(tr_schanuel_tensor_price_price_width (k:A ring) p
                        (rh_reflection_mirror_tip INSERT S) (\x:real^2. x))` THEN
  SUBGOAL_THEN `&0 <= W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `d = e / (&1 + W)` THEN
  SUBGOAL_THEN `&0 < d /\ d + W * d = e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 <= W` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Is:idx->bool`; `d:real`] TR_TENSOR_EVENTUALLY_BITS_TYPES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`)) THEN
  REWRITE_TAC[LE_ADD] THEN DISCH_TAC THEN
  ABBREV_TAC `Fs = {a:idx->num | !i. if i IN Is then a i <= N + 1 else a i = 0}` THEN
  MP_TAC(ISPECL [`Is:idx->bool`; `N + 1`] TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `Is:idx->bool`; `X:idx->bool`;
                 `v:idx->idx->A`; `{j:num | j < N + 1}`] RH_REFLECTION_MIRROR_TWIST_CV_POW) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(real^2)layout#(idx->A)->real`; `S:real^2->bool`;
                 `\x:real^2. x`;
                 `tr_tensor_layout_atom rh_reflection_mirror_tip (ixpow (X:idx->bool) (N + 1))`;
                 `ixpow (Is:idx->bool) (N + 1)`;
                 `rh_reflection_mirror_twist_expand (k:A ring) {j:num | j < N + 1} v
                    (\c j. ixapp {j:num | j < N + 1} c j)`;
                 `Fs:(idx->num)->bool`;
                 `\x:idx. \i:idx. if i IN Is
                                  then tr_tensor_word_type (N + 1)
                                         (\j. ixapp {j:num | j < N + 1} x j) i
                                  else 0`;
                 `rh_reflection_mirror_tip INSERT (S:real^2->bool)`; `\x:real^2. x`]
    RH_REFLECTION_MIRROR_TWIST_TAG_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; FINITE_INSERT; NOT_INSERT_EMPTY;
                 TR_TENSOR_LAYOUT_REL_ATOM] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[rh_reflection_mirror_twist_expand; tr_tensor_tpi; RING_PRODUCT];
      EXPAND_TAC "Fs" THEN ASM_SMT_TAC[TR_TENSOR_WORD_TYPE_LE];
      TRANS_TAC SUBSET_TRANS `tr_tensor_layout_supp (tr_tensor_layout_atom rh_reflection_mirror_tip
        (ixpow (X:idx->bool) (N + 1))) UNION tr_tensor_layout_supp (tr_tensor_layout_shared
        (S:real^2->bool) (\x:real^2. x) (ixpow (Is:idx->bool) (N + 1)))` THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_SUPP_PROD] THEN
      MP_TAC(ISPECL [`rh_reflection_mirror_tip`; `ixpow (X:idx->bool) (N + 1)`]
        TR_TENSOR_LAYOUT_SUPP_ATOM) THEN
      MP_TAC(ISPECL [`S:real^2->bool`; `\x:real^2. x`; `ixpow (Is:idx->bool) (N + 1)`]
        TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_SHARED) THEN
      ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW] THEN SET_TAC[];
      ASM_SMT_TAC[rh_reflection_mirror_twist_cv; ixpow;
        TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO;
        RH_REFLECTION_MIRROR_TWIST_CONTROLLED_CV_IN]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_reflection_mirror_twist_cv] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:idx->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i:idx. ~(i IN Is) ==> (a:idx->num) i = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:idx->num) IN Fs` THEN EXPAND_TAC "Fs" THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{i | i IN ixpow Is (N + 1) /\
         (\i'. if i' IN Is
               then tr_tensor_word_type (N + 1) (\j. ixapp {j:num | j < N + 1} i j) i'
               else 0) = (a:idx->num)} =
    rh_reflection_mirror_twist_words_of Is (N + 1) a`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[rh_reflection_mirror_twist_words_of; EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `N + 1` THEN EXISTS_TAC `a:idx->num` THEN
  REWRITE_TAC[ARITH_RULE `0 < N + 1`; rh_reflection_mirror_twist_cv_type] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_INHABITED_OF_CV THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `S:real^2->bool`; `ixpow (X:idx->bool) (N + 1)`;
      `rh_reflection_mirror_twist_expand (k:A ring) {j:num | j < N + 1} v
         (\c j. ixapp {j:num | j < N + 1} c j)`] THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; rh_reflection_mirror_twist_words_of; FINITE_RESTRICT;
      rh_reflection_mirror_twist_expand; tr_tensor_tpi; RING_PRODUCT];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ixpow]) THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_price_width (k:A ring) p
      (rh_reflection_mirror_tip INSERT S) (\x:real^2. x) *
    tr_tensor_bits (Fs:(idx->num)->bool) <= e * &(N + 1)`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `W * tr_tensor_bits (Fs:(idx->num)->bool)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; TR_TENSOR_BITS_NONNEG];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `W * (d * &(N + 1))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_LMUL]; ALL_TAC] THEN
    UNDISCH_TAC `d + W * d = e` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_POW; RH_REFLECTION_MIRROR_TWIST_CONTROLLED_CV_IN]);;
