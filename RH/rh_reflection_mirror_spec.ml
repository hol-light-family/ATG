(* ========================================================================= *)
(* The statement of the mirror bound of the ERH paper in the eventual form   *)
(* used downstream: the labels are a word Y of n digits and a permutation pi *)
(* of the n lanes, the base view copies Y to K1 and pi to S, and revealing   *)
(* the permuted word (Y o pi^-1) at (-1,1) raises the central price by at    *)
(* least n log q times the cone integral minus 5 / T.                        *)
(*                                                                           *)
(*   rh_reflection_mirror_permuted n x        the permuted word of a label x *)
(*   rh_reflection_mirror_base_view q n S K1  the base view                  *)
(*   (the mirror bound is not a constant; it is the statement of the theorem *)
(*    RH_REFLECTION_MIRROR_MIRROR_BOUND of                                   *)
(*    RH/rh_reflection_mirror_bound.ml, written with the constants of this   *)
(*    file)                                                                  *)
(*                                                                           *)
(* Encoding (views of Tensor/rh_price_view_defs.ml).                         *)
(* - Label codes (constants shared with the files that use the mirror        *)
(*   labels). A word of n digits below q, or of n numbers below n, is coded  *)
(*   by rh_reflection_mirror_word_code n b, the ixfun code over the numbers  *)
(*   below n of the values Ixn (b i), for b:num->num (only b i for i < n     *)
(*   matters); it is decoded by rh_reflection_mirror_word_of n w (num        *)
(*   values; the residue of a digit j < q in integer_mod_ring q is the       *)
(*   integer &j). The words of n digits below q are the format               *)
(*   rh_reflection_mirror_words q n = ixpow (ixnums q) n; the permutations   *)
(*   of the n lanes are the format rh_reflection_mirror_perms n of the codes *)
(*   of the permutations pm of the numbers below n (pm permutes that set, so *)
(*   pm is the identity from n on), decoded by                               *)
(*   rh_reflection_mirror_perm_of n c (such a permutation); the labels are   *)
(*   the format rh_reflection_mirror_labels q n, the ixprod of               *)
(*   rh_reflection_mirror_words q n and rh_reflection_mirror_perms n, with   *)
(*   the word and the permutation of a label x the codes ixfst x, ixsnd x.   *)
(*   The inverse of a permutation is the HOL inverse of the decoded          *)
(*   permutation.                                                            *)
(* - A view of the plane is a view V:(real^2)view with carrier the format    *)
(*   of its labels (here rh_reflection_mirror_labels q n); the copies and    *)
(*   the sup of views are rh_view_copies D s f, rh_view_copy D s f and       *)
(*   rh_view_sup, D the carrier. Finite sets of points of the plane are sets *)
(*   of real^2 (FINITE in the lemmas that need it;                           *)
(*   rh_reflection_mirror_mirror_data includes their finiteness). The point  *)
(*   with entries -1 and 1 is vector[-- &1; &1].                             *)
(* - The mirror bound: q is prime (prime q); the plane price is a value      *)
(*   function J with rh_plane_price (integer_mod_ring q)                     *)
(*   (rh_triv_av (integer_mod_ring q)) J; its central price is               *)
(*   rh_price_center (integer_mod_ring q) J; the cutoff T is tc (T is the    *)
(*   HOL truth constant); eventually is ?N. !n. N <= n ==> ...; the cone     *)
(*   integral, of P$2 - P$1 over the points P with 0 < P$1 < P$2, is         *)
(*   rh_angular_integral of the integrand times the indicator (as in         *)
(*   rh_resonance_cone_integral of RH/rh_resonance_secant_cone.ml); the      *)
(*   logarithm is log(&q) (q prime, so q >= 2).                              *)
(* - Helper theorems on the codes (finiteness, cardinalities q EXP n and     *)
(*   FACT n, coding and decoding), the base view (carrier and relation) and  *)
(*   the permuted word on codes (RH_REFLECTION_MIRROR_PERMUTED: for the      *)
(*   codes of b and pm it is the code of \i. b (inverse pm i)).              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/permutations.ml";;
needs "RH/rh_reflection_mirror_data.ml";;
needs "Tensor/rh_price_view_cost.ml";;
needs "RH/rh_angular_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Codes of words, permutations and the mirror labels.                       *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_word_code = new_definition
 `rh_reflection_mirror_word_code (n:num) (b:num->num) =
    ixfun {i:num | i < n} (\i. Ixn (b i))`;;

let rh_reflection_mirror_word_of = new_definition
 `rh_reflection_mirror_word_of (n:num) (w:idx) =
    \i:num. @j:num. ixapp {i:num | i < n} w i = Ixn j`;;

let rh_reflection_mirror_words = new_definition
 `rh_reflection_mirror_words (q:num) (n:num) = ixpow (ixnums q) n`;;

let rh_reflection_mirror_perms = new_definition
 `rh_reflection_mirror_perms (n:num) =
    IMAGE (rh_reflection_mirror_word_code n)
          {pm:num->num | pm permutes {i:num | i < n}}`;;

let rh_reflection_mirror_perm_of = new_definition
 `rh_reflection_mirror_perm_of (n:num) (c:idx) =
    \i:num. if i < n then rh_reflection_mirror_word_of n c i else i`;;

let rh_reflection_mirror_labels = new_definition
 `rh_reflection_mirror_labels (q:num) (n:num) =
    ixprod (rh_reflection_mirror_words q n) (rh_reflection_mirror_perms n)`;;

let RH_REFLECTION_MIRROR_WORD_CODE_INJ = prove
 (`!n (b:num->num) b'.
        rh_reflection_mirror_word_code n b = rh_reflection_mirror_word_code n b' <=>
        !i. i < n ==> b i = b' i`,
  SIMP_TAC[rh_reflection_mirror_word_code; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT;
           IN_ELIM_THM; TR_BASIC_IDX_INJ]);;

let RH_REFLECTION_MIRROR_SPEC_SELECT_LEMMA = prove
 (`!x:A. (@y. x = y) = x`,
  GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]);;

let RH_REFLECTION_MIRROR_WORD_OF_CODE = prove
 (`!n (b:num->num) i.
        i < n
        ==> rh_reflection_mirror_word_of n (rh_reflection_mirror_word_code n b) i =
            b i`,
  SIMP_TAC[rh_reflection_mirror_word_of; rh_reflection_mirror_word_code;
           TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM;
           TR_BASIC_IDX_INJ; RH_REFLECTION_MIRROR_SPEC_SELECT_LEMMA]);;

let RH_REFLECTION_MIRROR_WORDS = prove
 (`!q n. FINITE (rh_reflection_mirror_words q n) /\
         CARD (rh_reflection_mirror_words q n) = q EXP n /\
         (!w. w IN rh_reflection_mirror_words q n <=>
              ?b. (!i. i < n ==> b i < q) /\
                  w = rh_reflection_mirror_word_code n b) /\
         (!w. w IN rh_reflection_mirror_words q n
              ==> (!i. i < n ==> rh_reflection_mirror_word_of n w i < q) /\
                  rh_reflection_mirror_word_code n
                    (rh_reflection_mirror_word_of n w) = w)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!w. w IN rh_reflection_mirror_words q n
        ==> (!i. i < n ==> rh_reflection_mirror_word_of n w i < q) /\
            rh_reflection_mirror_word_code n
              (rh_reflection_mirror_word_of n w) = w`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[rh_reflection_mirror_words; ixpow] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> ixapp {i:num | i < n} w i =
              Ixn (rh_reflection_mirror_word_of n w i) /\
              rh_reflection_mirror_word_of n w i < q`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`{i:num | i < n}`; `\i:num. ixnums q`; `w:idx`; `i:num`]
                    TR_BASIC_IXAPP_IN_IXPI) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; TR_BASIC_IN_IXNUMS] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[rh_reflection_mirror_word_of; TR_BASIC_IDX_INJ;
        RH_REFLECTION_MIRROR_SPEC_SELECT_LEMMA];
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`{i:num | i < n}`; `\i:num. ixnums q`; `w:idx`]
                    TR_BASIC_IXFUN_IXAPP) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      ASM_SIMP_TAC[rh_reflection_mirror_word_code; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT;
        IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_reflection_mirror_words; TR_BASIC_FINITE_IXPOW; TR_BASIC_CARD_IXPOW;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; ixpow; rh_reflection_mirror_word_code;
    TR_BASIC_IN_IXPI; TR_BASIC_IN_IXNUMS]);;

let RH_REFLECTION_MIRROR_SPEC_PERM_OF_CODE_LEMMA = prove
 (`!n pm. pm permutes {i:num | i < n}
          ==> rh_reflection_mirror_perm_of n
                (rh_reflection_mirror_word_code n pm) = pm`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; rh_reflection_mirror_perm_of] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORD_OF_CODE; permutes]);;

let RH_REFLECTION_MIRROR_SPEC_CODE_INJ_LEMMA = prove
 (`!n pm pm'. pm permutes {i:num | i < n} /\ pm' permutes {i:num | i < n} /\
              rh_reflection_mirror_word_code n pm =
              rh_reflection_mirror_word_code n pm'
              ==> pm = pm'`,
  MESON_TAC[RH_REFLECTION_MIRROR_SPEC_PERM_OF_CODE_LEMMA]);;

let RH_REFLECTION_MIRROR_PERMS = prove
 (`!n. FINITE (rh_reflection_mirror_perms n) /\
       CARD (rh_reflection_mirror_perms n) = FACT n /\
       (!c. c IN rh_reflection_mirror_perms n <=>
            ?pm. pm permutes {i:num | i < n} /\
                 c = rh_reflection_mirror_word_code n pm) /\
       (!c. c IN rh_reflection_mirror_perms n
            ==> rh_reflection_mirror_perm_of n c permutes {i:num | i < n} /\
                rh_reflection_mirror_word_code n
                  (rh_reflection_mirror_perm_of n c) = c) /\
       rh_reflection_mirror_perms n SUBSET rh_reflection_mirror_words n n`,
  GEN_TAC THEN
  SUBGOAL_THEN `!c. c IN rh_reflection_mirror_perms n <=>
                    ?pm. pm permutes {i:num | i < n} /\
                         c = rh_reflection_mirror_word_code n pm`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_reflection_mirror_perms; IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_reflection_mirror_perms] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    SIMP_TAC[FINITE_PERMUTATIONS; FINITE_NUMSEG_LT];
    ASM_SMT_TAC[rh_reflection_mirror_perms; CARD_IMAGE_INJ; FINITE_PERMUTATIONS;
      FINITE_NUMSEG_LT; RH_REFLECTION_MIRROR_SPEC_CODE_INJ_LEMMA;
      CARD_PERMUTATIONS; CARD_NUMSEG_LT];
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_SPEC_PERM_OF_CODE_LEMMA];
    ASM_REWRITE_TAC[SUBSET; RH_REFLECTION_MIRROR_WORDS] THEN
    X_GEN_TAC `c:idx` THEN DISCH_THEN(X_CHOOSE_THEN `pm:num->num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `pm:num->num` THEN ASM_SMT_TAC[PERMUTES_IN_IMAGE]]);;

let RH_REFLECTION_MIRROR_LABELS = prove
 (`!q n. FINITE (rh_reflection_mirror_labels q n) /\
         CARD (rh_reflection_mirror_labels q n) = q EXP n * FACT n /\
         (~(q = 0) ==> ~(rh_reflection_mirror_labels q n = {}))`,
  REPEAT GEN_TAC THEN SIMP_TAC[rh_reflection_mirror_labels; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_CARD_IXPROD; RH_REFLECTION_MIRROR_WORDS; RH_REFLECTION_MIRROR_PERMS;
    TR_BASIC_IXPROD_EQ_EMPTY] THEN
  DISCH_TAC THEN REWRITE_TAC[DE_MORGAN_THM; GSYM MEMBER_NOT_EMPTY] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `rh_reflection_mirror_word_code n (\i. 0)` THEN
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORDS];
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_PERMS; PERMUTES_I]]);;

(* ------------------------------------------------------------------------- *)
(* The permuted word and the base view.                                      *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_permuted = new_definition
 `rh_reflection_mirror_permuted (n:num) (x:idx) =
    rh_reflection_mirror_word_code n
      (\i. rh_reflection_mirror_word_of n (ixfst x)
             (inverse (rh_reflection_mirror_perm_of n (ixsnd x)) i))`;;

let RH_REFLECTION_MIRROR_PERMUTED = prove
 (`!n (b:num->num) pm.
        pm permutes {i:num | i < n}
        ==> rh_reflection_mirror_permuted n
              (ixpair (rh_reflection_mirror_word_code n b)
                      (rh_reflection_mirror_word_code n pm)) =
            rh_reflection_mirror_word_code n (\i. b (inverse pm i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_reflection_mirror_permuted; TR_BASIC_IXPAIR;
    RH_REFLECTION_MIRROR_SPEC_PERM_OF_CODE_LEMMA;
    RH_REFLECTION_MIRROR_WORD_CODE_INJ] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORD_OF_CODE; PERMUTES_IN_IMAGE; PERMUTES_INVERSE]);;

let RH_REFLECTION_MIRROR_PERMUTED_IN = prove
 (`!q n x. x IN rh_reflection_mirror_labels q n
           ==> rh_reflection_mirror_permuted n x IN
               rh_reflection_mirror_words q n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_labels; TR_BASIC_IN_IXPROD;
    RH_REFLECTION_MIRROR_WORDS; RH_REFLECTION_MIRROR_PERMS] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_REFLECTION_MIRROR_PERMUTED] THEN
  EXISTS_TAC `\i:num. (b:num->num) (inverse (pm:num->num) i)` THEN
  ASM_SMT_TAC[PERMUTES_IN_IMAGE; PERMUTES_INVERSE]);;

let rh_reflection_mirror_base_view = new_definition
 `rh_reflection_mirror_base_view (q:num) (n:num) (S:real^2->bool)
                                 (K1:real^2->bool) =
    rh_view_sup (rh_view_copies (rh_reflection_mirror_labels q n) K1 ixfst)
                (rh_view_copies (rh_reflection_mirror_labels q n) S ixsnd)`;;

let RH_REFLECTION_MIRROR_BASE_VIEW_REL = prove
 (`!q n (S:real^2->bool) K1.
        FINITE S /\ FINITE K1
        ==> rh_view_carrier (rh_reflection_mirror_base_view q n S K1) =
            rh_reflection_mirror_labels q n /\
            !s x y. rh_view_rel (rh_reflection_mirror_base_view q n S K1) s x y <=>
                    x IN rh_reflection_mirror_labels q n /\
                    y IN rh_reflection_mirror_labels q n /\
                    (s IN K1 ==> ixfst x = ixfst y) /\
                    (s IN S ==> ixsnd x = ixsnd y)`,
  SIMP_TAC[rh_reflection_mirror_base_view; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES;
           INTER_IDEMPOT] THEN
  SMT_TAC[]);;
