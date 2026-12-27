(* ========================================================================= *)
(* Arithmetic data for the catalyst (general number field K): existence,     *)
(* for all large m, of boxes of amplifier copies, output values, shared      *)
(* interpolation scalars and catalyst boxes over the integers of K, with     *)
(* small losses (ERH_ACTIVATION_EXTRACTION_EXISTS_BOX).                      *)
(*                                                                           *)
(* General version of RH/rh_activation_extraction_box.ml, whose              *)
(* RH_ACTIVATION_EXTRACTION_EXISTS_BOX is for K = Q.                         *)
(*                                                                           *)
(*   (R)rh_activation_extraction_box, rh_activation_extraction_box k b and   *)
(*   its accessors _b, _w, _c, _z, _z_prime                                  *)
(*                               the boxes, of                               *)
(*                               RH/rh_activation_extraction_box.ml          *)
(*   ERH_ACTIVATION_EXTRACTION_EXISTS_BOX                                    *)
(*                               the existence of boxes                      *)
(*                                                                           *)
(* The boxes are polymorphic in the ring and are those of                    *)
(* RH/rh_activation_extraction_box.ml (record type                           *)
(* (R)rh_activation_extraction_box with the validity predicate               *)
(* rh_activation_extraction_box k b for a ring k:R ring).                    *)
(*                                                                           *)
(* Encoding of ERH_ACTIVATION_EXTRACTION_EXISTS_BOX                          *)
(* (RH/erh_primes_digit_defs.ml and RH/erh_primes_digit_box.ml).             *)
(*  - The number field K is k:A ring with number_field k; a box over the     *)
(*    integers of K is a b:(A)rh_activation_extraction_box valid for the     *)
(*    ring ring_of_integers k (its sets are finite subsets of the integers   *)
(*    of k).                                                                 *)
(*  - The width bound on O_K is erh_width_le (ring_of_integers k), which     *)
(*    includes membership in O_K. The integers modulo p are                  *)
(*    integer_mod_ring p and a map to them is a ring homomorphism from       *)
(*    ring_of_integers k; its injectivity on Z is injectivity on the set     *)
(*    rh_activation_extraction_box_z b.                                      *)
(*  - For all large m is explicit (all m at least some N); the logarithms    *)
(*    are log of natural numbers that are not zero (CARD of a nonempty       *)
(*    finite set, p > 0).                                                    *)
(* The lemmas ERH_ACTIVATION_EXTRACTION_BOX_SMALL_GROWTH, _SQ_EXP and        *)
(* _CARD_NUMS are internal.                                                  *)
(*                                                                           *)
(* Priority: prioritize_real; naturals, integers and ring elements typed.    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/erh_primes_digit_box.ml";;
needs "RH/rh_activation_extraction_box.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_ACTIVATION_EXTRACTION_BOX_SMALL_GROWTH = prove
 (`!(f:num->real) n e.
        0 < n /\ f n <= f 0 + &n * e
        ==> ?i. i < n /\ f (i + 1) <= f i + e`,
  REPEAT STRIP_TAC THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
    TAUT `~(p /\ q) <=> p ==> ~q`; REAL_NOT_LE]) THEN
  SUBGOAL_THEN `!j. j <= n ==> (f:num->real) 0 + &j * e <= f j` ASSUME_TAC THENL
   [INDUCT_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_OF_NUM_SUB; LE_1]);;

let ERH_ACTIVATION_EXTRACTION_BOX_SQ_EXP = prove
 (`!m. &(m EXP 2 + 1) <= exp(&2 * &m)`,
  GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 + &m) pow 2` THEN ASM_SMT_TAC[REAL_OF_NUM_POW; REAL_EXP_N; REAL_POW_LE2;
    REAL_EXP_LE_X]);;

let ERH_ACTIVATION_EXTRACTION_BOX_CARD_NUMS = prove
 (`!(k:A ring) N.
        number_field k
        ==> FINITE (IMAGE (ring_of_num k) (1..N)) /\
            CARD (IMAGE (ring_of_num k) (1..N)) = N /\
            ~(ring_0 k IN IMAGE (ring_of_num k) (1..N)) /\
            IMAGE (ring_of_num k) (1..N) SUBSET ring_carrier (ring_of_integers k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG];
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    ASM_SMT_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; number_field; RING_OF_NUM_EQ; CONG_MOD_0];
    ASM_SMT_TAC[IN_IMAGE; IN_NUMSEG; NUMBER_FIELD_RING_OF_NUM_EQ_0];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RING_OF_NUM; RING_OF_INTEGERS]]);;

let ERH_ACTIVATION_EXTRACTION_EXISTS_BOX = prove
 (`!(k:A ring) (H:real) (eps:real).
        number_field k /\ &0 <= H /\ &0 < eps
        ==> ?N. !m. N <= m
                ==> ?b:(A)rh_activation_extraction_box.
                        rh_activation_extraction_box (ring_of_integers k) b /\
                        (!x. erh_width_le (ring_of_integers k) x (H * &m)
                             ==> x IN rh_activation_extraction_box_w b) /\
                        (!p. 0 < p /\ &m pow 2 <= log(&p)
                             ==> !fh. ring_homomorphism
                                        (ring_of_integers k,integer_mod_ring p)
                                        fh
                                      ==> !x y. x IN
                                                rh_activation_extraction_box_z b /\
                                                y IN
                                                rh_activation_extraction_box_z b /\
                                                fh x = fh y
                                                ==> x = y) /\
                        log(&(CARD(rh_activation_extraction_box_c b))) <=
                        &(rh_activation_extraction_box_b b) * eps /\
                        log(&(CARD(rh_activation_extraction_box_z_prime b))) <=
                        log(&(CARD(rh_activation_extraction_box_z b))) + eps`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `A = &d * (H + &2) + &2` THEN
  ABBREV_TAC `Kc = H + A + &2` THEN
  SUBGOAL_THEN `&0 <= &d /\ &2 <= A /\ &0 <= Kc` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&2) <= &1 /\ log(&3) <= &2` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `A / eps + (&d * (Kc + &2)) / eps + &d * (Kc + &1) + &1`
    REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN EXISTS_TAC `N0 + 1` THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&N0 + &1 <= &m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A / eps /\ &0 <= (&d * (Kc + &2)) / eps /\
                &0 <= &d * (Kc + &1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `A <= &m * eps /\ &d * (Kc + &2) <= &m * eps /\
                &d * (Kc + &1) < &m /\ &1 <= &m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `B = m EXP 2` THEN
  SUBGOAL_THEN `0 < B /\ &B = &m pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_POW; EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&(B + 1)) <= &2 * &m` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP; ERH_ACTIVATION_EXTRACTION_BOX_SQ_EXP; LOG_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (erh_width_box (k:A ring) (H * &m)) /\
    ring_0 k IN erh_width_box k (H * &m) /\
    1 <= CARD (erh_width_box k (H * &m)) /\
    log(&(CARD (erh_width_box k (H * &m)))) <= &d * (H * &m + log(&3))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_WIDTH_BOX_FINITE; ERH_WIDTH_BOX_NONEMPTY; CARD_EQ_0; ERH_LOG_CARD_WIDTH_BOX_LE;
      REAL_LE_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `W = erh_width_box (k:A ring) (H * &m)` THEN
  ABBREV_TAC `nC = (B + 1) * CARD(W:A->bool)` THEN
  ABBREV_TAC `C = IMAGE (ring_of_num (k:A ring)) (1..nC)` THEN
  MP_TAC(ISPECL [`k:A ring`; `nC:num`] ERH_ACTIVATION_EXTRACTION_BOX_CARD_NUMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `log(&nC) <= A * &m /\ &nC <= exp(A * &m)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `log(&nC) <= A * &m` ASSUME_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `(B + 1) * CARD(W:A->bool) = nC`)) THEN
      ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; LOG_MUL; REAL_OF_NUM_LT; ARITH_RULE `0 < B + 1`;
        ARITH_RULE `1 <= n ==> 0 < n`] THEN
      MP_TAC(SPECL [`&d`; `log(&3)`; `&2 * &m`] REAL_LE_LMUL) THEN
      EXPAND_TAC "A" THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[EXP_LOG; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  ABBREV_TAC `s = \i. H * &m + A * &m + log(&(i + 1))` THEN
  SUBGOAL_THEN `!i. i <= B ==> (s:num->real) i <= Kc * &m` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "s" THEN EXPAND_TAC "Kc" THEN
    SUBGOAL_THEN `log(&(i + 1)) <= log(&(B + 1))` MP_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. &0 <= (s:num->real) i` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN EXPAND_TAC "s" THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= a /\ &0 <= b /\ &0 <= c ==> &0 <= a + b + c`;
      REAL_LE_MUL; REAL_POS; LOG_POS; REAL_OF_NUM_LE; ARITH_RULE `1 <= i + 1`;
      REAL_ARITH `&2 <= x ==> &0 <= x`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i. log(&(CARD(erh_width_box (k:A ring) ((s:num->real) i))))`;
    `B:num`; `eps:real`] ERH_ACTIVATION_EXTRACTION_BOX_SMALL_GROWTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ b <= c ==> b <= a + c`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_SIMP_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`;
        CARD_EQ_0; ERH_WIDTH_BOX_FINITE; GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `ring_0 (k:A ring)` THEN
      REWRITE_TAC[ERH_WIDTH_BOX_NONEMPTY];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&d * ((s:num->real) B + log(&3))` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ERH_LOG_CARD_WIDTH_BOX_LE];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&d * (Kc + &2) * &m` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL];
      MP_TAC(SPECL [`&d * (Kc + &2)`; `&m * eps`; `&m`] REAL_LE_RMUL) THEN
      REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rh_activation_extraction_box_mk B (W:A->bool) C
                (erh_width_box (k:A ring) ((s:num->real) i))
                (erh_width_box k (s (i + 1)))` THEN
  ASM_SIMP_TAC[rh_activation_extraction_box; rh_activation_extraction_box_b;
    rh_activation_extraction_box_w; rh_activation_extraction_box_c; rh_activation_extraction_box_z;
    rh_activation_extraction_box_z_prime; ERH_WIDTH_BOX_FINITE; RING_OF_INTEGERS] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[SUBSET; ERH_IN_WIDTH_BOX; erh_width_le];
    REWRITE_TAC[SUBSET; ERH_IN_WIDTH_BOX] THEN MESON_TAC[erh_width_le];
    REWRITE_TAC[SUBSET; ERH_IN_WIDTH_BOX] THEN MESON_TAC[erh_width_le];
    ASM SET_TAC[];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ring_0 (k:A ring)` THEN
    REWRITE_TAC[ERH_WIDTH_BOX_NONEMPTY];
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[ERH_IN_WIDTH_BOX] THEN
    SUBGOAL_THEN
     `ring_add (k:A ring) z (ring_mul k c w) =
      ring_add (ring_of_integers k) z (ring_mul (ring_of_integers k) c w)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MATCH_MP_TAC ERH_WIDTH_LE_ADD_OF_LE THEN
    MAP_EVERY EXISTS_TAC [`(s:num->real) i`; `A * &m + H * &m`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ERH_IN_WIDTH_BOX];
      MATCH_MP_TAC ERH_WIDTH_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `(c:A) IN C` THEN EXPAND_TAC "C" THEN
        REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN
        ASM_SMT_TAC[RING_OF_INTEGERS; ERH_WIDTH_LE_NAT_CAST];
        ASM_SMT_TAC[ERH_IN_WIDTH_BOX]];
      EXPAND_TAC "s" THEN REWRITE_TAC[REAL_EXP_ADD] THEN
      SUBGOAL_THEN `!j. exp(log(&(j + 1))) = &(j + 1)` (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN MATCH_MP_TAC EXP_LOG THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SMT_TAC[]];
    EXPAND_TAC "W" THEN REWRITE_TAC[ERH_IN_WIDTH_BOX];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN X_GEN_TAC `fh:A->int` THEN
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ERH_IN_WIDTH_BOX] THEN STRIP_TAC THEN
    MATCH_MP_TAC ERH_WIDTH_LE_EQ_OF_MAP_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `Kc * &m`; `p:num`; `fh:A->int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ERH_WIDTH_LE_MONO];
      ASM_SMT_TAC[ERH_WIDTH_LE_MONO];
      TRANS_TAC REAL_LTE_TRANS `&m pow 2` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `&d * (Kc + &1) * &m` THEN ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_2; REAL_MUL_ASSOC;
        REAL_LT_RMUL]];
    TRANS_TAC REAL_LE_TRANS `A * &m` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(&m * eps) * &m` THEN
    ASM_SMT_TAC[REAL_LE_RMUL]]);;
