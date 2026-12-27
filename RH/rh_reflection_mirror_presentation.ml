(* ========================================================================= *)
(* The two presentations of the tensor of the mirror bound of the ERH paper  *)
(* (in nats). The central price of the base view with the permuted word      *)
(* revealed at b is the real price of the raw tensor after the reveal (the   *)
(* twisted mirror tensor): RH_REFLECTION_MIRROR_CENTER_AFTER. The central    *)
(* price of the base view is width K1 times n log q plus width S times       *)
(* log n!: RH_REFLECTION_MIRROR_CENTER_BASE.                                 *)
(*                                                                           *)
(*   rh_reflection_mirror_raw_after q n S K1 b   the raw tensor after the    *)
(*                                               reveal at b                 *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_spec.ml,                                *)
(* RH/rh_reflection_mirror_twist_spec.ml, RH/rh_price_view_sum.ml).          *)
(* - rh_reflection_mirror_raw_after is the mirror tensor                     *)
(*   rh_reflection_mirror_twist_mirror_raw over integer_mod_ring q with the  *)
(*   index set K1 (its points given by the identity map) and the alphabet    *)
(*   ixnums q; it is a raw tensor, a pair (layout, values): FST and SND.     *)
(* - The plane price is J with rh_plane_price (integer_mod_ring q)           *)
(*   (rh_triv_av (integer_mod_ring q)) J; its central price and its real     *)
(*   price are rh_price_center (integer_mod_ring q) J and                    *)
(*   rh_flex_price_real J; S and K1 are FINITE sets of real^2; the           *)
(*   logarithms are log(&q) and log(&(FACT n)) (positive arguments); the     *)
(*   width is tr_tensor_flat_width.                                          *)
(* - The lemmas RH_REFLECTION_MIRROR_PRESENTATION_... are internal to the    *)
(*   proofs.                                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_price_view_sum.ml";;
needs "RH/rh_reflection_mirror_spec.ml";;
needs "RH/rh_reflection_mirror_twist_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_reflection_mirror_raw_after = new_definition
 `rh_reflection_mirror_raw_after (q:num) (n:num) (S:real^2->bool)
                                 (K1:real^2->bool) (b:real^2) =
    rh_reflection_mirror_twist_mirror_raw (integer_mod_ring q) K1
      (\x:real^2. x) b S (ixnums q) n`;;

let RH_REFLECTION_MIRROR_PRESENTATION_LABELS_IN = prove
 (`!q n x. x IN rh_reflection_mirror_labels q n
           ==> ixfst x IN rh_reflection_mirror_words q n /\
               ixsnd x IN rh_reflection_mirror_perms n /\
               ixpair (ixfst x) (ixsnd x) = x`,
  REWRITE_TAC[rh_reflection_mirror_labels; TR_BASIC_IXPROD_FST_SND]);;

let RH_REFLECTION_MIRROR_PRESENTATION_BASE_CENTER = prove
 (`!q n (S:real^2->bool) K1.
        FINITE S /\ FINITE K1 /\ vec 0 IN S /\ vec 0 IN K1
        ==> rh_view_center (rh_reflection_mirror_base_view q n S K1) =
            rh_reflection_mirror_base_view q n S K1`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_CENTER; RH_REFLECTION_MIRROR_BASE_VIEW_REL;
    RH_REFLECTION_MIRROR_PRESENTATION_LABELS_IN]);;

let RH_REFLECTION_MIRROR_PRESENTATION_BASE_PROD = prove
 (`!q n (S:real^2->bool) K1.
        FINITE S /\ FINITE K1
        ==> rh_reflection_mirror_base_view q n S K1 =
            rh_view_prod
              (rh_view_copies (rh_reflection_mirror_words q n) K1 (\x. x))
              (rh_view_copies (rh_reflection_mirror_perms n) S (\x. x))`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_REFLECTION_MIRROR_BASE_VIEW_REL; RH_VIEW_REL_PROD;
    RH_VIEW_REL_COPIES; rh_reflection_mirror_labels;
    RH_REFLECTION_MIRROR_PRESENTATION_LABELS_IN]);;

let RH_REFLECTION_MIRROR_PRESENTATION_NONEMPTY = prove
 (`!q n. ~(q = 0)
         ==> ~(rh_reflection_mirror_words q n = {}) /\
             ~(rh_reflection_mirror_perms n = {})`,
  REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; RH_REFLECTION_MIRROR_WORDS;
              RH_REFLECTION_MIRROR_PERMS] THENL
   [EXISTS_TAC `rh_reflection_mirror_word_code n (\i. 0)` THEN
    EXISTS_TAC `\i:num. 0` THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_SMT_TAC[PERMUTES_I]]);;

let RH_REFLECTION_MIRROR_PRESENTATION_RAW = prove
 (`!q n (S:real^2->bool) (K1:real^2->bool) b.
        FST (rh_reflection_mirror_raw_after q n S K1 b) =
        tr_tensor_layout_prod
          (tr_tensor_layout_shared (NONE INSERT IMAGE SOME K1)
             (rh_reflection_mirror_twist_opt_elim b (\x:real^2. x))
             (rh_reflection_mirror_words q n))
          (tr_tensor_layout_shared S (\s:real^2. s)
             (rh_reflection_mirror_perms n)) /\
        SND (rh_reflection_mirror_raw_after q n S K1 b) =
        \p. ring_sum (integer_mod_ring q) (rh_reflection_mirror_perms n)
              (\c. ring_mul (integer_mod_ring q)
                     (if !i j. i IN K1 /\ j < n
                               ==> ixapp {m:num | m < n}
                                     (ixapp (NONE INSERT IMAGE SOME K1) (ixfst p) NONE)
                                     (rh_reflection_mirror_perm_of n c j) =
                                   ixapp {m:num | m < n}
                                     (ixapp (NONE INSERT IMAGE SOME K1) (ixfst p)
                                        (SOME i)) j
                      then ring_1 (integer_mod_ring q)
                      else ring_0 (integer_mod_ring q))
                     (if ixsnd p = ixfun S (\i. c) then ring_1 (integer_mod_ring q)
                      else ring_0 (integer_mod_ring q)))`,
  REWRITE_TAC[rh_reflection_mirror_raw_after; rh_reflection_mirror_twist_mirror_raw;
              rh_tensor_rate_stamp; rh_reflection_mirror_words;
              TR_TENSOR_TMUL_APPLY]);;

let RH_REFLECTION_MIRROR_PRESENTATION_UNWIND = prove
 (`!S (s:A) C. (!i. i IN S ==> i = s ==> C) <=> (s IN S ==> C)`,
  MESON_TAC[]);;

let RH_REFLECTION_MIRROR_PRESENTATION_PLACE_VIEW = prove
 (`!q n (S:real^2->bool) (K1:real^2->bool) b.
        FINITE S /\ FINITE K1
        ==> rh_view_comap (rh_reflection_mirror_labels q n)
              (tr_tensor_layout_view
                 (FST (rh_reflection_mirror_raw_after q n S K1 b)))
              (\x. ixpair (ixfun (NONE INSERT IMAGE SOME K1)
                             (rh_reflection_mirror_twist_opt_elim
                                (rh_reflection_mirror_permuted n x) (\j. ixfst x)))
                          (ixfun S (\s. ixsnd x))) =
            rh_view_sup (rh_reflection_mirror_base_view q n S K1)
              (rh_view_copy (rh_reflection_mirror_labels q n) b
                 (rh_reflection_mirror_permuted n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (NONE INSERT IMAGE SOME (K1:real^2->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
    TR_TENSOR_LAYOUT_REL_VIEW; RH_REFLECTION_MIRROR_PRESENTATION_RAW;
    RH_REFLECTION_MIRROR_BASE_VIEW_REL; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_SHARED; RH_REFLECTION_MIRROR_WORDS; RH_REFLECTION_MIRROR_PERMS;
    TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI] THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x IN rh_reflection_mirror_labels q n` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `y IN rh_reflection_mirror_labels q n` THEN ASM_REWRITE_TAC[IMP_CONJ;
    FORALL_IN_INSERT; FORALL_IN_IMAGE; rh_reflection_mirror_twist_opt_elim;
    RH_REFLECTION_MIRROR_PRESENTATION_UNWIND] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_PRESENTATION_LABELS_IN;
    RH_REFLECTION_MIRROR_PERMUTED_IN; TR_BASIC_IXAPP_IXFUN]);;

let RH_REFLECTION_MIRROR_PRESENTATION_WORD_EQ = prove
 (`!q n w w'.
        w IN rh_reflection_mirror_words q n /\
        w' IN rh_reflection_mirror_words q n
        ==> (w = w' <=>
             !m. m < n ==> rh_reflection_mirror_word_of n w m =
                           rh_reflection_mirror_word_of n w' m)`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORDS; RH_REFLECTION_MIRROR_WORD_CODE_INJ]);;

let RH_REFLECTION_MIRROR_PRESENTATION_LETTER = prove
 (`!q n w m.
        w IN rh_reflection_mirror_words q n /\ m < n
        ==> ixapp {i:num | i < n} w m = Ixn (rh_reflection_mirror_word_of n w m)`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORDS; rh_reflection_mirror_word_code;
    TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT]);;

let RH_REFLECTION_MIRROR_PRESENTATION_WORD_ARITH = prove
 (`!n (K1:real^2->bool) pm (y:num->num) a (c:real^2->num->num).
        pm permutes {i:num | i < n} /\ vec 0 IN K1
        ==> ((!m. m < n ==> y (inverse pm m) = a m) /\
             (!x. x IN K1 ==> !m. m < n ==> y m = c x m) <=>
             (!m. m < n ==> y m = c (vec 0) m) /\
             (!i m. i IN K1 /\ m < n ==> a (pm m) = c i m))`,
  ASM_SMT_TAC[PERMUTES_IN_IMAGE; PERMUTES_INVERSES]);;

let RH_REFLECTION_MIRROR_PRESENTATION_PLACE_EQ = prove
 (`!q n (K1:real^2->bool) Y j u.
        FINITE K1 /\ vec 0 IN K1 /\
        Y IN rh_reflection_mirror_words q n /\ j IN rh_reflection_mirror_perms n /\
        u IN ixpi (NONE INSERT IMAGE SOME K1) (\i. rh_reflection_mirror_words q n)
        ==> (ixfun (NONE INSERT IMAGE SOME K1)
               (rh_reflection_mirror_twist_opt_elim
                  (rh_reflection_mirror_permuted n (ixpair Y j)) (\i. Y)) = u <=>
             Y = ixapp (NONE INSERT IMAGE SOME K1) u (SOME (vec 0)) /\
             !i m. i IN K1 /\ m < n
                   ==> ixapp {m:num | m < n}
                         (ixapp (NONE INSERT IMAGE SOME K1) u NONE)
                         (rh_reflection_mirror_perm_of n j m) =
                       ixapp {m:num | m < n}
                         (ixapp (NONE INSERT IMAGE SOME K1) u (SOME i)) m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (NONE INSERT IMAGE SOME (K1:real^2->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`NONE INSERT IMAGE SOME (K1:real^2->bool)`;
                 `\i:(real^2)option. rh_reflection_mirror_words q n`; `u:idx`]
    TR_BASIC_IXFUN_IXAPP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FORALL_IN_INSERT; FORALL_IN_IMAGE;
    rh_reflection_mirror_twist_opt_elim] THEN
  SUBGOAL_THEN
   `ixapp (NONE INSERT IMAGE SOME K1) u NONE IN rh_reflection_mirror_words q n /\
    (!i. i IN K1 ==> ixapp (NONE INSERT IMAGE SOME (K1:real^2->bool)) u (SOME i) IN
                     rh_reflection_mirror_words q n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; X_GEN_TAC `i:real^2` THEN DISCH_TAC] THEN
    ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; IN_INSERT; IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ixpair Y j IN rh_reflection_mirror_labels q n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_reflection_mirror_labels; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_REFLECTION_MIRROR_PERMUTED_IN) THEN
  SUBGOAL_THEN `rh_reflection_mirror_perm_of n j permutes {i:num | i < n}`
  ASSUME_TAC THENL [ASM_SMT_TAC[RH_REFLECTION_MIRROR_PERMS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_PRESENTATION_WORD_EQ] THEN
  ABBREV_TAC `pm = rh_reflection_mirror_perm_of n j` THEN
  ABBREV_TAC `A = ixapp (NONE INSERT IMAGE SOME (K1:real^2->bool)) u NONE` THEN
  ASM_SIMP_TAC[rh_reflection_mirror_permuted; TR_BASIC_IXPAIR;
    RH_REFLECTION_MIRROR_WORD_OF_CODE] THEN
  SUBGOAL_THEN
   `!x. x IN K1
        ==> (Y = ixapp (NONE INSERT IMAGE SOME (K1:real^2->bool)) u (SOME x) <=>
             !m. m < n ==> rh_reflection_mirror_word_of n Y m =
                           rh_reflection_mirror_word_of n
                             (ixapp (NONE INSERT IMAGE SOME K1) u (SOME x)) m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[RH_REFLECTION_MIRROR_PRESENTATION_WORD_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i m. i IN K1 /\ m < n
          ==> (ixapp {m:num | m < n} A (pm m) =
               ixapp {m:num | m < n}
                 (ixapp (NONE INSERT IMAGE SOME (K1:real^2->bool)) u (SOME i)) m <=>
               rh_reflection_mirror_word_of n A (pm m) =
               rh_reflection_mirror_word_of n
                 (ixapp (NONE INSERT IMAGE SOME K1) u (SOME i)) m)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE; RH_REFLECTION_MIRROR_PRESENTATION_LETTER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(BETA_RULE(ISPECL [`n:num`; `K1:real^2->bool`; `pm:num->num`;
     `rh_reflection_mirror_word_of n Y`; `rh_reflection_mirror_word_of n A`;
     `\x:real^2. rh_reflection_mirror_word_of n
                   (ixapp (NONE INSERT IMAGE SOME K1) u (SOME x))`]
     RH_REFLECTION_MIRROR_PRESENTATION_WORD_ARITH)) THEN
  ASM_REWRITE_TAC[]);;

let RH_REFLECTION_MIRROR_PRESENTATION_COND_MUL = prove
 (`!(k:A ring) a b.
        ring_mul k (if a then ring_1 k else ring_0 k)
                   (if b then ring_1 k else ring_0 k) =
        if a /\ b then ring_1 k else ring_0 k`,
  ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1]);;

let RH_REFLECTION_MIRROR_PRESENTATION_PUSH_PLACE = prove
 (`!q n (S:real^2->bool) (K1:real^2->bool) b p.
        FINITE S /\ FINITE K1 /\ vec 0 IN S /\ vec 0 IN K1 /\
        p IN tr_tensor_layout_fmt (FST (rh_reflection_mirror_raw_after q n S K1 b))
        ==> rh_view_push (integer_mod_ring q) (rh_reflection_mirror_labels q n)
              (\x. ixpair (ixfun (NONE INSERT IMAGE SOME K1)
                             (rh_reflection_mirror_twist_opt_elim
                                (rh_reflection_mirror_permuted n x) (\j. ixfst x)))
                          (ixfun S (\s. ixsnd x)))
              (\x. ring_1 (integer_mod_ring q)) p =
            SND (rh_reflection_mirror_raw_after q n S K1 b) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 4 DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (NONE INSERT IMAGE SOME (K1:real^2->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_PRESENTATION_RAW; TR_TENSOR_LAYOUT_REL_PROD;
               TR_TENSOR_LAYOUT_REL_SHARED; RH_REFLECTION_MIRROR_WORDS;
               RH_REFLECTION_MIRROR_PERMS; TR_BASIC_IN_IXPROD] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:idx` (X_CHOOSE_THEN `v:idx` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR; RH_VIEW_PUSH_APPLY; rh_reflection_mirror_labels] THEN
  SIMP_TAC[RH_VIEW_PUSH_SUM_IXPROD_LEMMA; RH_REFLECTION_MIRROR_WORDS;
           RH_REFLECTION_MIRROR_PERMS] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  ABBREV_TAC `Y0 = ixapp (NONE INSERT IMAGE SOME (K1:real^2->bool)) u (SOME (vec 0))` THEN
  SUBGOAL_THEN `Y0 IN rh_reflection_mirror_words q n` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; IN_INSERT; IN_IMAGE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (integer_mod_ring q) (rh_reflection_mirror_words q n)
      (\Y. if Y = Y0 then
             ring_sum (integer_mod_ring q) (rh_reflection_mirror_perms n)
               (\c. if (!i j. i IN (K1:real^2->bool) /\ j < n
                              ==> ixapp {m:num | m < n}
                                    (ixapp (NONE INSERT IMAGE SOME K1) u NONE)
                                    (rh_reflection_mirror_perm_of n c j) =
                                  ixapp {m:num | m < n}
                                    (ixapp (NONE INSERT IMAGE SOME K1) u (SOME i)) j) /\
                       v = ixfun (S:real^2->bool) (\i. c)
                    then ring_1 (integer_mod_ring q) else ring_0 (integer_mod_ring q))
           else ring_0 (integer_mod_ring q))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `Y:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!c. c IN rh_reflection_mirror_perms n
          ==> (ixfun (NONE INSERT IMAGE SOME K1)
                 (rh_reflection_mirror_twist_opt_elim
                    (rh_reflection_mirror_permuted n (ixpair Y c)) (\j. Y)) = u <=>
               Y = Y0 /\
               !i m. i IN K1 /\ m < n
                     ==> ixapp {m:num | m < n}
                           (ixapp (NONE INSERT IMAGE SOME (K1:real^2->bool)) u NONE)
                           (rh_reflection_mirror_perm_of n c m) =
                         ixapp {m:num | m < n}
                           (ixapp (NONE INSERT IMAGE SOME K1) u (SOME i)) m)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RH_REFLECTION_MIRROR_PRESENTATION_PLACE_EQ];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_DELTA; RING_SUM; RH_REFLECTION_MIRROR_PRESENTATION_COND_MUL]);;

let RH_REFLECTION_MIRROR_CENTER_AFTER = prove
 (`!q n (S:real^2->bool) (K1:real^2->bool) (b:real^2)
    (J:plane_price_int).
        prime q /\
        rh_plane_price (integer_mod_ring q) (rh_triv_av (integer_mod_ring q)) J /\
        FINITE S /\ FINITE K1 /\ vec 0 IN S /\ vec 0 IN K1
        ==> rh_price_center (integer_mod_ring q) J
              (rh_view_sup (rh_reflection_mirror_base_view q n S K1)
                 (rh_view_copy (rh_reflection_mirror_labels q n) b
                    (rh_reflection_mirror_permuted n))) =
            rh_flex_price_real J
              (FST (rh_reflection_mirror_raw_after q n S K1 b))
              (SND (rh_reflection_mirror_raw_after q n S K1 b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_flex_price (integer_mod_ring q) (rh_triv_av (integer_mod_ring q))
      (J:plane_price_int)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_plane_price; rh_price]; ALL_TAC] THEN
  REWRITE_TAC[rh_price_center; rh_flex_price_real] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_CENTER_SUP_LEFT;
               RH_REFLECTION_MIRROR_PRESENTATION_BASE_CENTER] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `rh_triv_av (integer_mod_ring q)`;
    `J:plane_price_int`; `FST (rh_reflection_mirror_raw_after q n S K1 b)`;
    `rh_view_sup (rh_reflection_mirror_base_view q n S K1)
       (rh_view_copy (rh_reflection_mirror_labels q n) b
          (rh_reflection_mirror_permuted n))`;
    `\x. ixpair (ixfun (NONE INSERT IMAGE SOME (K1:real^2->bool))
                   (rh_reflection_mirror_twist_opt_elim
                      (rh_reflection_mirror_permuted n x) (\j. ixfst x)))
                (ixfun (S:real^2->bool) (\s. ixsnd x))`;
    `\x:idx. ring_1 (integer_mod_ring q)`] RH_PRICE_COST_REALIZE) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_REFLECTION_MIRROR_BASE_VIEW_REL;
               RH_VIEW_REL_COPY; INTER_IDEMPOT; RH_REFLECTION_MIRROR_LABELS;
               RH_REFLECTION_MIRROR_PRESENTATION_PLACE_VIEW; RING_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; RH_REFLECTION_MIRROR_PRESENTATION_RAW; RING_SUM;
    RH_REFLECTION_MIRROR_PRESENTATION_PUSH_PLACE]);;

let RH_REFLECTION_MIRROR_CENTER_BASE = prove
 (`!q n (S:real^2->bool) (K1:real^2->bool)
    (J:plane_price_int).
        prime q /\
        rh_plane_price (integer_mod_ring q) (rh_triv_av (integer_mod_ring q)) J /\
        FINITE S /\ FINITE K1 /\ vec 0 IN S /\ vec 0 IN K1
        ==> rh_price_center (integer_mod_ring q) J
              (rh_reflection_mirror_base_view q n S K1) =
            tr_tensor_flat_width K1 * (&n * log(&q)) +
            tr_tensor_flat_width S * log(&(FACT n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_REFLECTION_MIRROR_PRESENTATION_NONEMPTY) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN
   `rh_flex_price (integer_mod_ring q) (rh_triv_av (integer_mod_ring q))
      (J:plane_price_int)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_price; rh_plane_price]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_price_center; RH_REFLECTION_MIRROR_PRESENTATION_BASE_CENTER;
    RH_REFLECTION_MIRROR_PRESENTATION_BASE_PROD; RH_PRICE_COST_PROD_ONE;
    RH_VIEW_REL_COPIES; RH_REFLECTION_MIRROR_WORDS; RH_REFLECTION_MIRROR_PERMS] THEN
  ASM_SMT_TAC[RH_PRICE_COST_COPIES; RH_REFLECTION_MIRROR_WORDS;
    RH_REFLECTION_MIRROR_PERMS; RH_BOT_ADD; rh_bot_unbot; REAL_OF_NUM_POW;
    LOG_POW; rh_plane_price]);;
