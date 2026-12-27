(* ========================================================================= *)
(* The mirror bound from unfolding and the twist theorem (as in the ERH      *)
(* paper, without explicit evaluation). On the doubled diagonal the unfolded *)
(* price is at least the mixed width plus the flat width of K1, in bits      *)
(* (RH_REFLECTION_MIRROR_BOUND_LOWER); with the twist limit formula on the   *)
(* mirror tensor this bounds the limit of the normalized mirror cost below   *)
(* by the truncated angular integral, which gives the eventual bound         *)
(* (RH_REFLECTION_MIRROR_MIRROR_BOUND).                                      *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_spec.ml,                                *)
(* RH/rh_reflection_mirror_width_law.ml, RH/rh_reflection_mirror_cross.ml,   *)
(* RH/rh_reflection_mirror_fit_unfold_pages.ml,                              *)
(* RH/rh_reflection_mirror_twist_spec.ml).                                   *)
(* RH_REFLECTION_MIRROR_MIRROR_BOUND states the mirror bound itself (no      *)
(* constant names it), with the constants and the encodings of               *)
(* RH/rh_reflection_mirror_spec.ml. The coefficients are                     *)
(* integer_mod_ring q, of type int. No law is a hypothesis; the proofs cite  *)
(* theorems:                                                                 *)
(* - the width law RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW of                    *)
(*   RH/rh_reflection_mirror_mean_width.ml, in the lower bound, for its      *)
(*   conjunct rh_reflection_mirror_width_law_eq_width at the types           *)
(*   (:int) (:real^2+real^2) (:(real^2)option): the width of the doubled     *)
(*   diagonal sites (rh_reflection_mirror_twist_double of the identity on    *)
(*   K1 and rh_reflection_mirror_reveal_site) on the two pages;              *)
(* - the law RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE derived from it in the     *)
(*   same file, for the plane price;                                         *)
(* - RH_REFLECTION_MIRROR_MIXED_LE of RH/rh_reflection_mirror_cross.ml, in   *)
(*   the lower bound;                                                        *)
(* - the twist statement RH_REFLECTION_MIRROR_TWIST_STATEMENT of             *)
(*   RH/rh_reflection_mirror_twist_main.ml, at the types (:int) (:real^2),   *)
(*   with the index set K1 of real^2;                                        *)
(* - RH_REFLECTION_MIRROR_UNFOLD_PAGES of                                    *)
(*   RH/rh_reflection_mirror_fit_unfold_proof.ml, in the lower bound, at     *)
(*   the type int.                                                           *)
(* The lemmas RH_REFLECTION_MIRROR_BOUND_ZMOD, _SITES, _LOWER, _ALGEBRA are  *)
(* internal.                                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_spec.ml";;
needs "RH/rh_reflection_mirror_width_law.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
needs "RH/rh_reflection_mirror_fit_unfold_pages.ml";;
needs "RH/rh_reflection_mirror_presentation.ml";;
needs "RH/rh_reflection_mirror_gain.ml";;
needs "RH/rh_spectral_price_tensor_price.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
needs "RH/rh_reflection_mirror_fit_unfold_proof.ml";;
needs "RH/rh_reflection_mirror_twist_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: integer_mod_ring q, the doubled sites, the unfolding     *)
(* lower bound.                                                              *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_BOUND_ZMOD = prove
 (`!q. prime q
       ==> field (integer_mod_ring q) /\ ~(number_field (integer_mod_ring q)) /\
           FINITE (ring_carrier (integer_mod_ring q)) /\
           &0 < log(&q) /\ &0 < log(&2) /\
           FINITE (ixnums q) /\ ~(ixnums q = {}) /\
           tr_tensor_bits (ixnums q) = log(&q) / log(&2) /\
           &0 < tr_tensor_bits (ixnums q)`,
  ASM_SMT_TAC[PRIME_GE_2; LOG_POS_LT; TR_BASIC_FINITE_IXNUMS;
    TR_BASIC_CARD_IXNUMS; CARD_CLAUSES; FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
    TR_TENSOR_BITS_EQ; REAL_LT_DIV; number_field; INTEGER_MOD_RING_CHAR]);;
let RH_REFLECTION_MIRROR_BOUND_SITES = prove
 (`!(K1:real^2->bool) (S:real^2->bool).
        IMAGE (rh_reflection_mirror_twist_double (\x:real^2. x)
                 rh_reflection_mirror_reveal_site S)
              (NONE INSERT IMAGE SOME K1) =
        rh_reflection_mirror_page2 S rh_reflection_mirror_reveal_site INSERT
        IMAGE rh_reflection_mirror_page1 K1 /\
        IMAGE (rh_reflection_mirror_twist_double (\x:real^2. x)
                 rh_reflection_mirror_reveal_site S)
              (NONE INSERT IMAGE SOME K1) SUBSET rh_reflection_mirror_pages S`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMAGE_CLAUSES; GSYM IMAGE_o; o_DEF;
              rh_reflection_mirror_twist_double; rh_reflection_mirror_twist_opt_elim] THEN
  REWRITE_TAC[ETA_AX; INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE;
              RH_REFLECTION_MIRROR_PAGES] THEN
  REWRITE_TAC[rh_reflection_mirror_page1] THEN MESON_TAC[]);;
let RH_REFLECTION_MIRROR_BOUND_LOWER = prove
 (`!q (p:(real^2)layout#(idx->int)->real)
    (t:(real^2+real^2)layout#(idx->int)->real) tc K0 K1 (S:real^2->bool).
        prime q /\ rh_reflection_mirror_mirror_data tc K0 K1 S /\
        tr_schanuel_tensor_price_is_price (integer_mod_ring q) p /\
        (!a b. tr_schanuel_tensor_price_price_d (integer_mod_ring q) p a b =
               dist(a,b)) /\
        rh_reflection_mirror_twist_laws (integer_mod_ring q) p S t
        ==> (rh_reflection_mirror_mixed tc K0 K1 + tr_tensor_flat_width K1) *
            tr_tensor_bits (ixnums q) <=
            t (tr_schanuel_tensor_price_raw_obj (integer_mod_ring q)
                 (tr_schanuel_tensor_price_raw_label (integer_mod_ring q)
                    (NONE INSERT IMAGE SOME K1)
                    (rh_reflection_mirror_twist_double (\x:real^2. x)
                       rh_reflection_mirror_reveal_site S)
                    (ixnums q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_REFLECTION_MIRROR_BOUND_ZMOD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_REFLECTION_MIRROR_MIRROR_DATA_CONTROLS) THEN
  SUBGOAL_THEN `FINITE (K1:real^2->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_reflection_mirror_mirror_data]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (NONE INSERT IMAGE SOME (K1:real^2->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC `u = tr_schanuel_tensor_price_raw_obj (integer_mod_ring q)
       (tr_schanuel_tensor_price_raw_label (integer_mod_ring q)
          (NONE INSERT IMAGE SOME (K1:real^2->bool))
          (rh_reflection_mirror_twist_double (\x:real^2. x)
             rh_reflection_mirror_reveal_site S)
          (ixnums q))` THEN
  SUBGOAL_THEN
   `(u:(real^2+real^2)layout#(idx->int)) IN
    rh_tensor_rate_objs (integer_mod_ring q) (rh_reflection_mirror_pages S) /\
    ~(u = tr_schanuel_tensor_price_obj_zero (integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
      TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE; TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_LABEL;
      RH_REFLECTION_MIRROR_BOUND_SITES];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL(ISPEC `integer_mod_ring q` RH_REFLECTION_MIRROR_UNFOLD_PAGES)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(real^2+real^2)layout#(idx->int)->real`
    STRIP_ASSUME_TAC) THEN
  TRANS_TAC REAL_LE_TRANS `(r:(real^2+real^2)layout#(idx->int)->real) u` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_price_width (integer_mod_ring q) r
      (NONE INSERT IMAGE SOME (K1:real^2->bool))
      (rh_reflection_mirror_twist_double (\x:real^2. x)
         rh_reflection_mirror_reveal_site S) =
    rh_reflection_mirror_wid (integer_mod_ring q) r
      (rh_reflection_mirror_page2 S rh_reflection_mirror_reveal_site INSERT
       IMAGE rh_reflection_mirror_page1 K1)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(CONJUNCT1(PURE_ONCE_REWRITE_RULE[rh_reflection_mirror_width_law]
      (INST_TYPE [`:int`,`:A`; `:real^2+real^2`,`:S`; `:(real^2)option`,`:B`]
         RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW))) THEN
    ASM_SMT_TAC[rh_reflection_mirror_width_law_eq_width; RH_REFLECTION_MIRROR_BOUND_SITES];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_MIXED_LE]);;

let RH_REFLECTION_MIRROR_BOUND_ALGEBRA = prove
 (`!Fv L0 e0 bq ca cb fk fs lf n lq l2 c.
        &0 < lq /\ &0 < l2 /\ &1 <= n /\ bq = lq / l2 /\
        e0 = (L0 / bq - fk) - c /\
        Fv = (ca / l2 - fs * (lf / l2)) / n /\
        cb = fk * (n * lq) + fs * lf /\
        abs(Fv - L0) < e0 * bq
        ==> n * (lq * c) <= ca - cb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < bq /\ &0 < n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `e0 * bq = L0 - (fk + c) * bq` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < bq` THEN
    REWRITE_TAC[GSYM(ASSUME `bq = lq / l2`)] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `Fv * (l2 * n) = ca - fs * lf /\ bq * (l2 * n) = lq * n`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(l2 = &0) /\ ~(n = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `((fk + c) * bq) * (l2 * n) <= Fv * (l2 * n)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The mirror bound.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_MIRROR_BOUND = prove
 (`!q (J:plane_price_int) tc K0 K1 S.
        prime q /\
        rh_plane_price (integer_mod_ring q)
          (rh_triv_av (integer_mod_ring q)) J /\
        rh_reflection_mirror_mirror_data tc K0 K1 S
        ==> ?N. !n. N <= n
                    ==> &n * (log(&q) *
                              (rh_angular_integral
                                 (\P:real^2. if &0 < P$1 /\ P$1 < P$2
                                             then P$2 - P$1 else &0) -
                               &5 / tc)) <=
                        rh_price_center (integer_mod_ring q) J
                          (rh_view_sup
                             (rh_reflection_mirror_base_view q n S K1)
                             (rh_view_copy (rh_reflection_mirror_labels q n)
                                (vector[-- &1; &1])
                                (rh_reflection_mirror_permuted n))) -
                        rh_price_center (integer_mod_ring q) J
                          (rh_reflection_mirror_base_view q n S K1)`,
  (REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_REFLECTION_MIRROR_BOUND_ZMOD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_REFLECTION_MIRROR_MIRROR_DATA_CONTROLS) THEN
  SUBGOAL_THEN
   `FINITE (K1:real^2->bool) /\ FINITE (S:real^2->bool) /\ &1 <= tc /\
    vec 0 IN K1 /\ vec 0 IN S /\ ~(rh_reflection_mirror_reveal_site IN S)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_reflection_mirror_mirror_data; rh_reflection_mirror_reveal_site; VECTOR_2];
    ALL_TAC]) THEN
  (ABBREV_TAC `p = rh_price_to_tensor_price (integer_mod_ring q)
                    (J:plane_price_int)` THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_is_price (integer_mod_ring q)
      (p:(real^2)layout#(idx->int)->real) /\
    (!a b. tr_schanuel_tensor_price_price_d (integer_mod_ring q) p a b =
           dist(a,b))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_TO_TENSOR_PRICE; rh_plane_price; RH_PRICE_TO_TENSOR_PRICE_D];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:int`,`:A`; `:real^2`,`:B`]
    RH_REFLECTION_MIRROR_TWIST_STATEMENT) THEN
  DISCH_THEN(MP_TAC o SPECL [`integer_mod_ring q`; `S:real^2->bool`;
                             `p:(real^2)layout#(idx->int)->real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(real^2+real^2)layout#(idx->int)->real`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o SPECL [`K1:real^2->bool`; `\x:real^2. x`;
                             `rh_reflection_mirror_reveal_site`; `ixnums q`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; DISCH_TAC]) THEN
  (ABBREV_TAC
   `L0 = (t:(real^2+real^2)layout#(idx->int)->real)
           (tr_schanuel_tensor_price_raw_obj (integer_mod_ring q)
              (tr_schanuel_tensor_price_raw_label (integer_mod_ring q)
                 (NONE INSERT IMAGE SOME (K1:real^2->bool))
                 (rh_reflection_mirror_twist_double (\x:real^2. x)
                    rh_reflection_mirror_reveal_site S)
                 (ixnums q)))` THEN
  SUBGOAL_THEN
   `(rh_reflection_mirror_mixed tc K0 K1 + tr_tensor_flat_width K1) *
    tr_tensor_bits (ixnums q) <= L0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_BOUND_LOWER];
    ALL_TAC] THEN
  ABBREV_TAC
   `full = rh_angular_integral
             (\P:real^2. if &0 < P$1 /\ P$1 < P$2 then P$2 - P$1 else &0)` THEN
  SUBGOAL_THEN `&0 < tc` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= tc` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `full - &5 / tc < L0 / tr_tensor_bits (ixnums q) - tr_tensor_flat_width K1`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `tc:real` RH_REFLECTION_MIRROR_FULL_LE_TRUNCATED) THEN
    MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TRUNCATED_LE_MIXED) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&4 / tc < &5 / tc` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV2_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `rh_reflection_mirror_mixed tc K0 K1 + tr_tensor_flat_width K1 <=
                  L0 / tr_tensor_bits (ixnums q)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC]) THEN
  (FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REALLIM_SEQUENTIALLY]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `((L0 / tr_tensor_bits (ixnums q) - tr_tensor_flat_width (K1:real^2->bool)) -
     (full - &5 / tc)) * tr_tensor_bits (ixnums q)`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `MAX N 1` THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX N 1 <= n <=> N <= n /\ 1 <= n`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (SUBGOAL_THEN
   `(p:(real^2)layout#(idx->int)->real)
      (tr_schanuel_tensor_price_raw_obj (integer_mod_ring q)
        (rh_reflection_mirror_twist_mirror_raw (integer_mod_ring q) K1
           (\x:real^2. x) rh_reflection_mirror_reveal_site S (ixnums q) n)) =
    rh_price_center (integer_mod_ring q) J
      (rh_view_sup (rh_reflection_mirror_base_view q n S K1)
         (rh_view_copy (rh_reflection_mirror_labels q n) (vector [-- &1; &1])
            (rh_reflection_mirror_permuted n))) / log(&2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM rh_reflection_mirror_raw_after; rh_reflection_mirror_reveal_site;
      RH_REFLECTION_MIRROR_CENTER_AFTER] THEN
    EXPAND_TAC "p" THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `tr_tensor_flat_width`; `J:plane_price_int`;
                   `FST(rh_reflection_mirror_raw_after q n S K1
                          (vector[-- &1; &1]))`;
                   `SND(rh_reflection_mirror_raw_after q n S K1
                          (vector[-- &1; &1]))`]
           RH_PRICE_TO_TENSOR_PRICE_APPLY) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[rh_plane_price];
        REWRITE_TAC[rh_reflection_mirror_raw_after;
                    rh_reflection_mirror_twist_mirror_raw;
                    rh_tensor_rate_stamp; RING_SUM]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_wid (integer_mod_ring q)
      (p:(real^2)layout#(idx->int)->real) S = tr_tensor_flat_width S /\
    tr_tensor_bits (rh_reflection_mirror_perms n) =
    log(&(FACT n)) / log(&2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE; RH_REFLECTION_MIRROR_PERMS; CARD_CLAUSES;
     FACT_NZ; TR_TENSOR_BITS_EQ];
    ALL_TAC]) THEN
  (MATCH_MP_TAC RH_REFLECTION_MIRROR_BOUND_ALGEBRA THEN
  MAP_EVERY EXISTS_TAC
   [`((p:(real^2)layout#(idx->int)->real)
       (tr_schanuel_tensor_price_raw_obj (integer_mod_ring q)
          (rh_reflection_mirror_twist_mirror_raw (integer_mod_ring q) K1
             (\x:real^2. x) rh_reflection_mirror_reveal_site S (ixnums q) n)) -
      rh_reflection_mirror_wid (integer_mod_ring q) p S *
      tr_tensor_bits (rh_reflection_mirror_perms n)) / &n`;
    `L0:real`;
    `(L0 / (log (&q) / log (&2)) - tr_tensor_flat_width (K1:real^2->bool)) -
     (full - &5 / tc)`;
    `log (&q) / log (&2)`; `tr_tensor_flat_width (K1:real^2->bool)`;
    `tr_tensor_flat_width (S:real^2->bool)`; `log(&(FACT n))`; `log(&2)`] THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_CENTER_BASE THEN ASM_REWRITE_TAC[]));;
