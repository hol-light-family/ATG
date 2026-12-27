(* ========================================================================= *)
(* The tests of a calibration state that the spectral synthesis compares:    *)
(* the neutral signals, the lock test (cipher taps and Z taps), the neutral  *)
(* test, the flag test, the archive and the archive with reserve; their      *)
(* purity and fees; and the splice of two assignments (X-side of the first,  *)
(* Z-side of the second) with the exchange of the Z-sides as an isomorphism  *)
(* of the product environment.                                               *)
(*                                                                           *)
(*   beal_cal_state_signals k s q A st t        the neutral signals          *)
(*   beal_cal_state_lock_test k s q A st U      the lock test                *)
(*   beal_cal_state_neutral_test k s q A st U   the neutral test             *)
(*   beal_cal_state_flag_test k s q A st U t v  the flag test                *)
(*   beal_cal_state_archive k s q A st          the archive                  *)
(*   beal_cal_state_archive_plus k s q A st m H the archive with reserve     *)
(*   beal_cal_state_splice s A x y              the splice of x and y        *)
(*   beal_cal_state_swap_z s A                  the exchange of the Z-sides  *)
(*                                              (a map on the codes of the   *)
(*                                              pairs of assignments)        *)
(*                                                                           *)
(* BEAL_CAL_STATE_NEUTRAL_TEST_ADD: the neutral test plus the taps of the    *)
(* signals, lowered by c, is the pure test beal_cal_state_pure_test at       *)
(* t - c. BEAL_CAL_STATE_FLAG_TAPS_EQ: the flag taps of the signals as an    *)
(* iterated sum of single taps. BEAL_CAL_STATE_LOCK_TEST_TAPS: the lock test *)
(* has only taps. BEAL_CAL_STATE_NEUTRAL_TEST_PURE, _ARCHIVE_PURE,           *)
(* _ARCHIVE_PLUS_PURE: purity. BEAL_CAL_STATE_FEE_NEUTRAL_TEST,              *)
(* _FEE_ARCHIVE_PLUS: the fees are those of beal_cal_state_marks and of      *)
(* beal_cal_state_old_marks. BEAL_CAL_STATE_SPLICE_SPLICE: the splice of the *)
(* splice of x, y and the splice of y, x is x. BEAL_CAL_STATE_SPLICE_REL:    *)
(* the splice respects beal_cone_env_rel. BEAL_CAL_STATE_SWAP_Z_IS_ISO: the  *)
(* exchange is an isomorphism. BEAL_CAL_STATE_X_SPLICE, _Z_SPLICE: the X     *)
(* half of the primed outputs at a splice is that at its first assignment,   *)
(* the Z half that at its second.                                            *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_state.ml,                         *)
(* Beal/beal_calibration_primed.ml and                                       *)
(* Beal/beal_neutral_substitution_syntax.ml).                                *)
(* - Everything is at the field type complex: k:complex ring, s:beal_input,  *)
(*   st:beal_cal_state with beal_cal_state k s q A st. The environment of    *)
(*   the packet of the state is beal_packet_env (beal_cal_state_ix s A)      *)
(*   (beal_cal_state_p st), written out; its assignments are                 *)
(*   beal_packet_assign of the same arguments.                               *)
(* - THE ROW INDEX is the pair of arguments (j:idx) (n:num)                  *)
(*   (Beal/beal_calibration_primed.ml): a sum over the row index is the      *)
(*   iterated sum over A and {n | n < q}, in the form of                     *)
(*   BEAL_CAL_STATE_TAPS_EQ. The inner sums are over the index sets          *)
(*   beal_cal_x_coord m (the argument of beal_cal_cipher_val),               *)
(*   beal_cal_coord m (the argument of beal_cal_state_z), ixnums 2 (the      *)
(*   argument of beal_cal_flag_val), with m = beal_spectral_input_m s.       *)
(* - beal_cal_state_signals k s q A st t is the triple (cut,y,t) of          *)
(*   Beal/beal_neutral_substitution_syntax.ml on the index SET               *)
(*   ixprod A (ixnums q): at the code c the row is ixfst c and the batch     *)
(*   coordinate is @n. ixsnd c = Ixn n; the pair y c x is that of            *)
(*   beal_cal_state_x at the X coordinates ixinr (Ixn 0), ixinr (Ixn 1).     *)
(*   BEAL_CAL_STATE_SIGNALS_CLAUSES evaluates the components at              *)
(*   ixpair j (Ixn n); BEAL_CAL_STATE_SIGNALS is the validity. The sums      *)
(*   beal_ns_signals_taps and beal_ns_signals_flag_taps of the signals are   *)
(*   over that set of codes; BEAL_CAL_STATE_NEUTRAL_TEST_ADD and             *)
(*   BEAL_CAL_STATE_FLAG_TAPS_EQ compare them with the iterated sums.        *)
(* - Sums of tests are beal_wp_test_sum k E J f, the sum of two tests is     *)
(*   beal_wp_test_add; a test of taps only, a pure test and the fee of a     *)
(*   test are beal_wp_test_taps, beal_wp_test_pure k, beal_wp_test_fee k E.  *)
(*   The argument m of beal_cal_state_ask is written (0).                    *)
(* - beal_cal_state_splice: an assignment is a code in ixpi over             *)
(*   beal_cal_state_ix s A; the splice is the ixfun that takes the component *)
(*   of x at the letters ixpair a (ixinl i) (the X-side) and of y at         *)
(*   ixpair a (ixinr i) (the Z-side). BEAL_CAL_STATE_SPLICE_LETTER states    *)
(*   the two clauses of the definition on the letters. It needs neither k    *)
(*   nor the state.                                                          *)
(* - beal_cal_state_swap_z s A is a map on the codes ixpair x y of the pairs *)
(*   of assignments; that it is a permutation of the pairs is                *)
(*   BEAL_CAL_STATE_SWAP_Z (it maps the pairs to pairs), _SWAP_Z_SWAP_Z (an  *)
(*   involution) and _SWAP_Z_BIJ. The product environment is                 *)
(*   beal_cone_env_prod E E and an isomorphism of environments is            *)
(*   beal_cone_env_is_iso.                                                   *)
(* - Hypotheses. BEAL_CAL_STATE_LOCK_TEST_TAPS and _FEE_NEUTRAL_TEST hold    *)
(*   for all arguments; BEAL_CAL_STATE_FEE_ARCHIVE_PLUS, _SPLICE_REL,        *)
(*   _SWAP_Z_IS_ISO, _X_SPLICE, _Z_SPLICE have FINITE A only (no validity of *)
(*   the state or of the input); _X_SPLICE and _Z_SPLICE hold for all j, n,  *)
(*   x, y, at every coordinate i in beal_cal_coord m.                        *)
(*   BEAL_CAL_STATE_SPLICE_SPLICE has FINITE A: the codes of the assignments *)
(*   exist for a finite index set only.                                      *)
(* - In BEAL_CAL_STATE_FLAG_TAPS_EQ the variable U is a free parameter (the  *)
(*   X-letter part of beal_cal_flag_h, which the right side does not use).   *)
(* The typing of the definitions: BEAL_CAL_STATE_SIGNALS;                    *)
(* BEAL_CAL_STATE_LOCK_TEST, _NEUTRAL_TEST, _FLAG_TEST, _ARCHIVE,            *)
(* _ARCHIVE_PLUS (the five are tests on the environment of the packet, for   *)
(* all arguments); BEAL_CAL_STATE_SPLICE (the splice of two assignments is   *)
(* an assignment); BEAL_CAL_STATE_SWAP_Z.                                    *)
(* Inputs: Beal/beal_calibration_calibrated.ml (beal_cal_state_pure_test),   *)
(* Beal/beal_calibration_primed.ml (beal_cal_state_x, beal_cal_state_z,      *)
(* beal_cal_state_ask, beal_cal_cipher_val, beal_cal_flag_val,               *)
(* BEAL_CAL_STATE_TAPS_EQ, BEAL_CAL_STATE_RESP_PURE; with it the state and   *)
(* its bounds), Beal/beal_neutral_substitution_syntax.ml (beal_ns_signals,   *)
(* beal_ns_signals_taps, beal_ns_signals_flag_taps).                         *)
(* Proofs of the two identities between sums of tests                        *)
(* (BEAL_CAL_STATE_NEUTRAL_TEST_ADD, BEAL_CAL_STATE_FLAG_TAPS_EQ). The sum   *)
(* over ixprod A (ixnums q) is the iterated sum over A and {n | n < q}       *)
(* (BEAL_CAL_TEST_SUM_IXPROD of Beal/beal_calibration_state_identities.ml,   *)
(* then BEAL_SB_TEST_SUM_IXNUMS: ixnums q = IMAGE Ixn {n | n < q}), and      *)
(* BEAL_CAL_STATE_SIGNALS_CLAUSES evaluates the signals at ixpair j (Ixn n). *)
(* BEAL_CAL_STATE_NEUTRAL_TEST_ADD: the right side by BEAL_CAL_STATE_TAPS_EQ *)
(* at the action beal_cal_act_pure k s U (t - c) (BEAL_CAL_ACT_PURE); the    *)
(* sum over the letters is split in three (BEAL_SB_TEST_SUM_LETTER: the      *)
(* cipher letters, the two last X letters, the Z letters);                   *)
(* BEAL_CAL_STATE_RESP_PURE gives the three signals and                      *)
(* BEAL_CAL_ACT_PURE_CLAUSES, BEAL_CAL_PURE_H the depths; the three iterated *)
(* sums of the left side are joined by BEAL_SB_TEST_SUM_ADD3.                *)
(* BEAL_CAL_STATE_FLAG_TAPS_EQ: the signal of beal_ns_signals_flag_arg is    *)
(* the two-term ring_sum of beal_cal_flag_val (BEAL_SB_TEST_RING_SUM_2); the *)
(* tops by BEAL_CAL_FLAG_H.                                                  *)
(* Both identities hold for all q (q = 0: empty sums) and for every finite A *)
(* (A empty: empty sums); the taps on the two sides are the same HOL terms   *)
(* (beal_wp_tap_mk with pointwise equal signals), so no typing of the        *)
(* summands is needed for the comparison of the summands.                    *)
(* Lemmas of the proofs (prefix BEAL_SB_TEST_): BEAL_SB_TEST_SUM_IXNUMS,     *)
(* BEAL_SB_TEST_RING_SUM_2, BEAL_SB_TEST_SUM_IXSUM, BEAL_SB_TEST_SUM_LETTER, *)
(* BEAL_SB_TEST_SUM_SUM_APPLY, BEAL_SB_TEST_SUM_ADD3.                        *)
(* Arithmetic priority: real. Natural-number binders (q, n, m) annotated.    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_calibrated.ml";;
needs "Beal/beal_calibration_primed.ml";;
needs "Beal/beal_neutral_substitution_syntax.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The neutral signals of a state and its tests.                             *)
(* ------------------------------------------------------------------------- *)

(* The neutral signals with common increment t: the triple (cut,y,t) on the  *)
(* index set ixprod A (ixnums q); the signal at the code c =                 *)
(* ixpair j (Ixn n) is the pair of the two last X coordinates of the primed  *)
(* outputs at (j,n)                                                          *)
let beal_cal_state_signals = new_definition
 `beal_cal_state_signals (k:complex ring) (s:beal_input) (q:num)
                         (A:idx->bool) (st:beal_cal_state) (t:real) =
    (beal_angle_cut (beal_packet_angle (beal_cal_state_p st)),
     (\(c:idx) (x:idx).
         (beal_cal_state_x k s q A st (ixfst c) (@n. ixsnd c = Ixn n) x
                           (ixinr (Ixn 0)),
          beal_cal_state_x k s q A st (ixfst c) (@n. ixsnd c = Ixn n) x
                           (ixinr (Ixn 1)))),
     (\c:idx. beal_cal_state_d st (ixfst c) + t))`;;

let beal_cal_state_lock_test = new_definition
 `beal_cal_state_lock_test (k:complex ring) (s:beal_input) (q:num)
                           (A:idx->bool) (st:beal_cal_state) (U:real) =
    beal_wp_test_add
      (beal_wp_test_sum k
         (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)) A
         (\j. beal_wp_test_sum k
                (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
                {n:num | n < q}
                (\n. beal_wp_test_sum k
                       (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                       (beal_cal_x_coord (beal_spectral_input_m s))
                       (\i. beal_cal_state_ask s A st
                              (\x. beal_cal_cipher_val k s
                                     (beal_cal_state_x k s q A st j n x) i)
                              (beal_cal_state_d st j + U) 0))))
      (beal_wp_test_sum k
         (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)) A
         (\j. beal_wp_test_sum k
                (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
                {n:num | n < q}
                (\n. beal_wp_test_sum k
                       (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                       (beal_cal_coord (beal_spectral_input_m s))
                       (\i. beal_cal_state_ask s A st
                              (\x. beal_cal_state_z k s q A st j n x i)
                              (beal_cal_state_d st j) 0))))`;;

(* The neutral test: test with markers, cipher and Z *)
let beal_cal_state_neutral_test = new_definition
 `beal_cal_state_neutral_test (k:complex ring) (s:beal_input) (q:num)
                              (A:idx->bool) (st:beal_cal_state) (U:real) =
    beal_wp_test_add (beal_cal_state_marks k s q A st)
                     (beal_cal_state_lock_test k s q A st U)`;;

(* The flag test: with exact flag taps on X *)
let beal_cal_state_flag_test = new_definition
 `beal_cal_state_flag_test (k:complex ring) (s:beal_input) (q:num)
                           (A:idx->bool) (st:beal_cal_state) (U:real)
                           (t:real) (v:complex->bool) =
    beal_wp_test_add (beal_cal_state_neutral_test k s q A st U)
      (beal_ns_signals_flag_taps k
         (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
         (ixprod A (ixnums q)) (beal_cal_state_signals k s q A st t)
         (beal_spectral_input_flag s v))`;;

(* The archive: only old markers and basal taps *)
let beal_cal_state_archive = new_definition
 `beal_cal_state_archive (k:complex ring) (s:beal_input) (q:num)
                         (A:idx->bool) (st:beal_cal_state) =
    beal_wp_test_add (beal_cal_state_old_marks k s q A st)
                     (beal_cal_state_taps k s q A st (beal_cal_act_idle k))`;;

(* The archive with reserve *)
let beal_cal_state_archive_plus = new_definition
 `beal_cal_state_archive_plus (k:complex ring) (s:beal_input) (q:num)
                              (A:idx->bool) (st:beal_cal_state) (m:num)
                              (H:real) =
    beal_wp_test_add (beal_cal_state_archive k s q A st)
      (beal_cal_state_reserve k s q A st (beal_cal_act_idle k) m H)`;;

(* The components of the signals of a state, at a code ixpair j (Ixn n) *)
let BEAL_CAL_STATE_SIGNALS_CLAUSES = prove
 (`!k s (q:num) A st t j (n:num) x.
        beal_ns_signals_cut (beal_cal_state_signals k s q A st t) =
        beal_angle_cut (beal_packet_angle (beal_cal_state_p st)) /\
        beal_ns_signals_y (beal_cal_state_signals k s q A st t)
                          (ixpair j (Ixn n)) x =
        (beal_cal_state_x k s q A st j n x (ixinr (Ixn 0)),
         beal_cal_state_x k s q A st j n x (ixinr (Ixn 1))) /\
        beal_ns_signals_t (beal_cal_state_signals k s q A st t)
                          (ixpair j (Ixn n)) =
        beal_cal_state_d st j + t`,
  ASM_SMT_TAC[beal_cal_state_signals; BEAL_NS_SIGNALS_CLAUSES;
    TR_BASIC_IXPAIR]);;

(* The signals of a state are signals on the environment of its packet *)
let BEAL_CAL_STATE_SIGNALS = prove
 (`!k s (q:num) A st t.
        FINITE A
        ==> beal_ns_signals k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (ixprod A (ixnums q)) (beal_cal_state_signals k s q A st t)`,
  ASM_SIMP_TAC[beal_cal_state_signals; BEAL_NS_SIGNALS_TUPLE; BEAL_CAL_STATE_X;
    BEAL_ANGLE_CUT_I; BEAL_PACKET_TYPED; BEAL_CAL_STATE_IX_FINITE]);;

(* The five are tests on the environment of the packet, for all arguments *)
let BEAL_CAL_STATE_LOCK_TEST = prove
 (`!k s (q:num) A st U.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_lock_test k s q A st U)`,
  ASM_SMT_TAC[beal_cal_state_lock_test; BEAL_WP_TEST_ADD; BEAL_WP_TEST_SUM]);;

let BEAL_CAL_STATE_NEUTRAL_TEST = prove
 (`!k s (q:num) A st U.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_neutral_test k s q A st U)`,
  ASM_SMT_TAC[beal_cal_state_neutral_test; BEAL_WP_TEST_ADD;
    BEAL_CAL_STATE_MARKS; BEAL_CAL_STATE_LOCK_TEST]);;

let BEAL_CAL_STATE_FLAG_TEST = prove
 (`!k s (q:num) A st U t v.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_flag_test k s q A st U t v)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[beal_cal_state_flag_test; BEAL_WP_TEST_ADD;
    BEAL_CAL_STATE_NEUTRAL_TEST; BEAL_NS_SIGNALS_FLAG_TAPS]);;

let BEAL_CAL_STATE_ARCHIVE = prove
 (`!k s (q:num) A st.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_archive k s q A st)`,
  ASM_SMT_TAC[beal_cal_state_archive; BEAL_WP_TEST_ADD;
    BEAL_CAL_STATE_OLD_MARKS; BEAL_CAL_STATE_TAPS]);;

let BEAL_CAL_STATE_ARCHIVE_PLUS = prove
 (`!k s (q:num) A st (m:num) H.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                        (beal_cal_state_p st))
                     (beal_cal_state_archive_plus k s q A st m H)`,
  ASM_SMT_TAC[beal_cal_state_archive_plus; BEAL_WP_TEST_ADD;
    BEAL_CAL_STATE_ARCHIVE; BEAL_CAL_STATE_RESERVE]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs of BEAL_CAL_STATE_NEUTRAL_TEST_ADD and               *)
(* BEAL_CAL_STATE_FLAG_TAPS_EQ (prefix BEAL_SB_TEST_): reindexing of sums of *)
(* tests.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* A sum of tests over the codes ixnums q is the sum over {n | n < q} (for   *)
(* all arguments)                                                            *)
let BEAL_SB_TEST_SUM_IXNUMS = prove
 (`!(k:K ring) E (q:num) (f:idx->beal_wp_test).
        beal_wp_test_sum k E (ixnums q) f =
        beal_wp_test_sum k E {n:num | n < q} (\n. f (Ixn n))`,
  ASM_SMT_TAC[beal_wp_test_sum; ixnums; beal_wp_test_monoid;
    BEAL_CONE_CSUM_IMAGE; BEAL_WP_TEST_MONOID]);;

(* A ring sum over the codes ixnums 2 *)
let BEAL_SB_TEST_RING_SUM_2 = prove
 (`!(r:A ring) f.
        f (Ixn 0) IN ring_carrier r /\ f (Ixn 1) IN ring_carrier r
        ==> ring_sum r (ixnums 2) f = ring_add r (f (Ixn 0)) (f (Ixn 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ixnums 2 = {Ixn 0, Ixn 1}` SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; RING_ADD_RZERO]);;

(* A sum of tests over ixsum X Y (no validity of the summands needed) *)
let BEAL_SB_TEST_SUM_IXSUM = prove
 (`!(k:K ring) E X Y (f:idx->beal_wp_test).
        FINITE X /\ FINITE Y
        ==> beal_wp_test_sum k E (ixsum X Y) f =
            beal_wp_test_add (beal_wp_test_sum k E X (\x. f (ixinl x)))
                             (beal_wp_test_sum k E Y (\y. f (ixinr y)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_test_sum; ixsum; beal_wp_test_monoid] THEN
  MP_TAC(ISPECL [`k:K ring`; `E:beal_env`] BEAL_WP_TEST_MONOID) THEN
  REWRITE_TAC[beal_wp_test_monoid] THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_CONE_CSUM_UNION o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE; TR_BASIC_IXSUM_INJ;
    BEAL_CONE_CSUM_IMAGE]);;

(* A sum of tests over the letters: the cipher letters, the two last X       *)
(* letters, the Z letters (BEAL_SB_TEST_SUM_IXSUM twice)                     *)
let BEAL_SB_TEST_SUM_LETTER = prove
 (`!(k:K ring) E (m:num) (f:idx->beal_wp_test).
        beal_wp_test_sum k E (beal_cal_letter m) f =
        beal_wp_test_add
          (beal_wp_test_add
             (beal_wp_test_sum k E (beal_cal_x_coord m)
                (\i. f (ixinl (ixinl i))))
             (beal_wp_test_sum k E {i:num | i < 2}
                (\i. f (ixinl (ixinr (Ixn i))))))
          (beal_wp_test_sum k E (beal_cal_coord m) (\i. f (ixinr i)))`,
  ASM_SMT_TAC[beal_cal_letter; BEAL_SB_TEST_SUM_IXSUM; BEAL_CAL_COORD_FINITE;
    beal_cal_coord; BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS;
    BEAL_SB_TEST_SUM_IXNUMS]);;

(* An iterated sum of tests is the pointwise iterated sum *)
let BEAL_SB_TEST_SUM_SUM_APPLY = prove
 (`!(k:K ring) E (X:I->bool) (Y:J->bool) (a:I->J->beal_wp_test).
        FINITE X /\ FINITE Y /\
        (!x y. x IN X /\ y IN Y ==> beal_wp_test k E (a x y))
        ==> beal_wp_test_sum k E X (\x. beal_wp_test_sum k E Y (\y. a x y)) =
            (\p. nsum X (\x. nsum Y (\y. a x y p)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `E:beal_env`; `X:I->bool`;
    `\x. beal_wp_test_sum (k:K ring) E (Y:J->bool)
           (\y. (a:I->J->beal_wp_test) x y)`] BEAL_WP_TEST_SUM_APPLY) THEN
  ASM_REWRITE_TAC[BEAL_WP_TEST_SUM] THEN ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY]);;

(* Three iterated sums of tests add up to the iterated sum of the sums *)
let BEAL_SB_TEST_SUM_ADD3 = prove
 (`!(k:K ring) E (X:I->bool) (Y:J->bool) (a:I->J->beal_wp_test) b c.
        FINITE X /\ FINITE Y /\
        (!x y. x IN X /\ y IN Y
               ==> beal_wp_test k E (a x y) /\ beal_wp_test k E (b x y) /\
                   beal_wp_test k E (c x y))
        ==> beal_wp_test_add
              (beal_wp_test_add
                 (beal_wp_test_sum k E X
                    (\x. beal_wp_test_sum k E Y (\y. a x y)))
                 (beal_wp_test_sum k E X
                    (\x. beal_wp_test_sum k E Y (\y. b x y))))
              (beal_wp_test_sum k E X
                 (\x. beal_wp_test_sum k E Y (\y. c x y))) =
            beal_wp_test_sum k E X
              (\x. beal_wp_test_sum k E Y
                     (\y. beal_wp_test_add
                            (beal_wp_test_add (a x y) (c x y)) (b x y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `E:beal_env`; `X:I->bool`; `Y:J->bool`;
    `\x y. beal_wp_test_add
             (beal_wp_test_add ((a:I->J->beal_wp_test) x y) (c x y))
             (b x y)`] BEAL_SB_TEST_SUM_SUM_APPLY) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_SB_TEST_SUM_SUM_APPLY] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_wp_test_add; FUN_EQ_THM] THEN
  X_GEN_TAC `p:(K)beal_wp_cmd#real` THEN
  ASM_SIMP_TAC[NSUM_ADD] THEN ARITH_TAC);;

let BEAL_CAL_STATE_NEUTRAL_TEST_ADD = prove
 (`!k emb s (q:num) A st U t c.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_wp_test_add (beal_cal_state_neutral_test k s q A st U)
              (beal_ns_signals_taps k
                 (beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))
                 (ixprod A (ixnums q))
                 (beal_cal_state_signals k s q A st t) c) =
            beal_cal_state_pure_test k s q A st U (t - c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_state_neutral_test; beal_cal_state_pure_test] THEN
  SUBGOAL_THEN
   `beal_cal_state_taps k s q A st (beal_cal_act_pure k s U (t - c)) =
    beal_wp_test_add (beal_cal_state_lock_test k s q A st U)
      (beal_ns_signals_taps k
         (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
         (ixprod A (ixnums q)) (beal_cal_state_signals k s q A st t) c)`
  SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[beal_wp_test_add; FUN_EQ_THM] THEN ARITH_TAC] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`; `s:beal_input`;
    `q:num`; `A:idx->bool`; `st:beal_cal_state`;
    `beal_cal_act_pure k s U (t - c)`] BEAL_CAL_STATE_TAPS_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CAL_ACT_PURE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[beal_cal_state_lock_test; beal_ns_signals_taps;
    BEAL_CAL_TEST_SUM_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_WP_TEST_SUM;
    BEAL_SB_TEST_SUM_IXNUMS; BEAL_SB_TEST_SUM_ADD3; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_SB_TEST_SUM_LETTER] THEN
  BINOP_TAC THENL [BINOP_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD; TR_BASIC_IXCASE;
                 BEAL_CAL_ACT_PURE_CLAUSES; BEAL_CAL_PURE_H;
                   BEAL_CAL_STATE_RESP_PURE];
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `Ixn i IN ixnums 2` ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_CAL_IN_LETTER; BEAL_CAL_IN_COORD; TR_BASIC_IXCASE;
      BEAL_CAL_ACT_PURE_CLAUSES; BEAL_CAL_PURE_H; BEAL_CAL_STATE_RESP_PURE;
      beal_cal_state_ask; beal_ns_signals_arg;
      BEAL_CAL_STATE_SIGNALS_CLAUSES] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
      (ARITH_RULE `i < 2 ==> i = 0 \/ i = 1`)) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_CAL_IN_LETTER; TR_BASIC_IXCASE;
                 BEAL_CAL_ACT_PURE_CLAUSES; REAL_ADD_RID;
                   BEAL_CAL_STATE_RESP_PURE]]);;

(* The flag taps of the signals as an iterated sum of single taps (i is a    *)
(* code in ixnums 2, as in beal_cal_flag_val)                                *)
let BEAL_CAL_STATE_FLAG_TAPS_EQ = prove
 (`!k emb s (q:num) A st U t v.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        v IN tr_arith_fin_place k
        ==> beal_ns_signals_flag_taps k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (ixprod A (ixnums q)) (beal_cal_state_signals k s q A st t)
              (beal_spectral_input_flag s v) =
            beal_wp_test_sum k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              A
              (\j. beal_wp_test_sum k
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))
                     {n:num | n < q}
                     (\n. beal_wp_test_sum k
                            (beal_packet_env (beal_cal_state_ix s A)
                                             (beal_cal_state_p st))
                            (ixnums 2)
                            (\i. beal_cal_state_ask s A st
                                   (\x. beal_cal_flag_val k s v
                                          (beal_cal_state_x k s q A st j n x)
                                          i)
                                   (beal_cal_state_d st j +
                                    beal_cal_flag_h s U t v (ixinr i)) 0)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_ns_signals_flag_taps;
    BEAL_CAL_TEST_SUM_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_WP_TEST_SUM] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_SB_TEST_SUM_IXNUMS] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cal_state_ask; beal_ns_signals_flag_arg;
              BEAL_CAL_STATE_SIGNALS_CLAUSES; beal_cal_flag_val] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
    (ARITH_RULE `i < 2 ==> i = 0 \/ i = 1`)) THEN
  SIMP_TAC[ARITH_EQ; BEAL_CAL_FLAG_H; BEAL_SB_TEST_RING_SUM_2; RING_MUL;
    RING_OF_INT; BEAL_CAL_STATE_X;
    beal_cal_mat_vec2; TR_BASIC_IDX_INJ] THEN
  BINOP_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* The lock test has only taps (for all arguments) *)
let BEAL_CAL_STATE_LOCK_TEST_TAPS = prove
 (`!k s (q:num) A st U.
        beal_wp_test_taps (beal_cal_state_lock_test k s q A st U)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cal_state_lock_test; beal_wp_test_taps;
              BEAL_WP_TEST_ALL_ADD] THEN
  ASM_SMT_TAC[BEAL_NS_TEST_ALL_SUM; beal_wp_test_taps;
    BEAL_CAL_STATE_ASK_TAPS]);;

let BEAL_CAL_STATE_NEUTRAL_TEST_PURE = prove
 (`!k emb s (q:num) A st U.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_wp_test_pure k (beal_cal_state_neutral_test k s q A st U)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[beal_cal_state_neutral_test;
    beal_wp_test_pure; BEAL_WP_TEST_ALL_ADD; BEAL_CAL_STATE_MARKS_PURE;
    BEAL_CAL_STATE_LOCK_TEST_TAPS; BEAL_WP_TEST_TAPS_PURE]);;

(* The fee of the neutral test (for all arguments: both summands are tests   *)
(* and the lock test has only taps)                                          *)
let BEAL_CAL_STATE_FEE_NEUTRAL_TEST = prove
 (`!k s (q:num) A st U.
        beal_wp_test_fee k
          (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
          (beal_cal_state_neutral_test k s q A st U) =
        beal_wp_test_fee k
          (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
          (beal_cal_state_marks k s q A st)`,
  ASM_SMT_TAC[beal_cal_state_neutral_test; BEAL_CAL_STATE_MARKS;
    BEAL_CAL_STATE_LOCK_TEST; BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_FEE_ADD;
    BEAL_WP_TEST_TAPS_FEE; BEAL_CAL_STATE_LOCK_TEST_TAPS; REAL_ADD_RID]);;

let BEAL_CAL_STATE_ARCHIVE_PURE = prove
 (`!k emb s (q:num) A st.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_wp_test_pure k (beal_cal_state_archive k s q A st)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[beal_cal_state_archive; beal_wp_test_pure;
    BEAL_WP_TEST_ALL_ADD; BEAL_CAL_STATE_OLD_MARKS_PURE;
    BEAL_CAL_STATE_TAPS_TAPS; BEAL_WP_TEST_TAPS_PURE]);;

let BEAL_CAL_STATE_ARCHIVE_PLUS_PURE = prove
 (`!k emb s (q:num) A st (m:num) H.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st
        ==> beal_wp_test_pure k (beal_cal_state_archive_plus k s q A st m H)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[beal_cal_state_archive_plus;
    beal_wp_test_pure; BEAL_WP_TEST_ALL_ADD; BEAL_CAL_STATE_ARCHIVE_PURE;
    BEAL_CAL_STATE_RESERVE_TAPS; BEAL_WP_TEST_TAPS_PURE]);;

(* The fee of the archive with reserve (FINITE A only: the taps and the      *)
(* reserve are tap tests, and all summands are tests for all arguments)      *)
let BEAL_CAL_STATE_FEE_ARCHIVE_PLUS = prove
 (`!k s (q:num) A st (m:num) H.
        FINITE A
        ==> beal_wp_test_fee k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_state_archive_plus k s q A st m H) =
            beal_wp_test_fee k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              (beal_cal_state_old_marks k s q A st)`,
  ASM_SMT_TAC[beal_cal_state_archive_plus; beal_cal_state_archive;
    BEAL_CAL_STATE_OLD_MARKS; BEAL_CAL_STATE_TAPS; BEAL_CAL_STATE_RESERVE;
    BEAL_WP_TEST_MULTISET; BEAL_CAL_STATE_ARCHIVE; BEAL_WP_TEST_FEE_ADD;
    BEAL_WP_TEST_TAPS_FEE; BEAL_CAL_STATE_TAPS_TAPS;
    BEAL_CAL_STATE_RESERVE_TAPS; REAL_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* The splice: exchange of the Z-sides of two assignments.                   *)
(* ------------------------------------------------------------------------- *)

(* The splice: take the X-side (the letters ixinl i) from the first          *)
(* assignment and the Z-side (the letters ixinr i) from the second           *)
let beal_cal_state_splice = new_definition
 `beal_cal_state_splice (s:beal_input) (A:idx->bool) (x:idx) (y:idx) =
    ixfun (beal_cal_state_ix s A)
      (\c. ixcase (\i:idx. ixapp (beal_cal_state_ix s A) x c)
                  (\i:idx. ixapp (beal_cal_state_ix s A) y c) (ixsnd c))`;;

(* The two clauses of the definition, on the letters of the assignment *)
let BEAL_CAL_STATE_SPLICE_LETTER = prove
 (`!s A x y a i b.
        FINITE A /\ a IN A /\ i IN beal_cal_coord (beal_spectral_input_m s)
        ==> beal_packet_letter (beal_cal_state_ix s A)
              (beal_cal_state_splice s A x y) (ixpair a (ixinl i)) b =
            beal_packet_letter (beal_cal_state_ix s A) x
              (ixpair a (ixinl i)) b /\
            beal_packet_letter (beal_cal_state_ix s A)
              (beal_cal_state_splice s A x y) (ixpair a (ixinr i)) b =
            beal_packet_letter (beal_cal_state_ix s A) y
              (ixpair a (ixinr i)) b`,
  ASM_SIMP_TAC[beal_packet_letter; beal_cal_state_splice; TR_BASIC_IXAPP_IXFUN;
    BEAL_CAL_STATE_IX_FINITE; BEAL_CAL_IN_STATE_IX; beal_cal_letter;
    TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR; TR_BASIC_IXCASE]);;

(* The splice of two assignments is an assignment *)
let BEAL_CAL_STATE_SPLICE = prove
 (`!s A st x y.
        FINITE A /\
        x IN beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st) /\
        y IN beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)
        ==> beal_cal_state_splice s A x y IN
            beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_packet_assign; beal_cal_state_splice;
    TR_BASIC_IXFUN_IN_IXPI; BEAL_CAL_STATE_IX_FINITE] THEN
  X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_cal_state_ix s A`; `beal_cal_state_p st`; `x:idx`;
                 `c:idx`] BEAL_PACKET_ASSIGN_APP) THEN
  MP_TAC(ISPECL [`beal_cal_state_ix s A`; `beal_cal_state_p st`; `y:idx`;
                 `c:idx`] BEAL_PACKET_ASSIGN_APP) THEN
  ASM_SMT_TAC[BEAL_CAL_STATE_IX_FINITE; beal_cal_state_ix; TR_BASIC_IN_IXPROD;
    beal_cal_letter; TR_BASIC_IN_IXSUM; TR_BASIC_IXPAIR; TR_BASIC_IXCASE]);;

let BEAL_CAL_STATE_SPLICE_SPLICE = prove
 (`!s A st x y.
        FINITE A /\
        x IN beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st) /\
        y IN beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st)
        ==> beal_cal_state_splice s A (beal_cal_state_splice s A x y)
                                      (beal_cal_state_splice s A y x) = x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`beal_cal_state_ix s A`; `beal_cal_state_p st`]
    BEAL_PACKET_ASSIGN_EXT) THEN
  ASM_SIMP_TAC[BEAL_CAL_STATE_IX_FINITE; BEAL_CAL_STATE_SPLICE] THEN
  ASM_SMT_TAC[beal_cal_state_ix; TR_BASIC_IN_IXPROD; beal_cal_letter;
    TR_BASIC_IN_IXSUM; BEAL_CAL_STATE_SPLICE_LETTER]);;

(* Swap the Z-sides between paired assignments (a map on the codes of the    *)
(* pairs; that it is a permutation of the pairs is the three statements      *)
(* below)                                                                    *)
let beal_cal_state_swap_z = new_definition
 `beal_cal_state_swap_z (s:beal_input) (A:idx->bool) (p:idx) =
    ixpair (beal_cal_state_splice s A (ixfst p) (ixsnd p))
           (beal_cal_state_splice s A (ixsnd p) (ixfst p))`;;

(* It maps the pairs of assignments to pairs of assignments *)
let BEAL_CAL_STATE_SWAP_Z = prove
 (`!s A st p.
        FINITE A /\
        p IN ixprod
          (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))
          (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))
        ==> beal_cal_state_swap_z s A p IN
            ixprod
              (beal_packet_assign (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))
              (beal_packet_assign (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; beal_cal_state_swap_z; TR_BASIC_IXPAIR;
    BEAL_CAL_STATE_SPLICE]);;

(* It is an involution *)
let BEAL_CAL_STATE_SWAP_Z_SWAP_Z = prove
 (`!s A st p.
        FINITE A /\
        p IN ixprod
          (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))
          (beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st))
        ==> beal_cal_state_swap_z s A (beal_cal_state_swap_z s A p) = p`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; beal_cal_state_swap_z; TR_BASIC_IXPAIR;
    BEAL_CAL_STATE_SPLICE_SPLICE]);;

(* beal_cal_state_swap_z s A is a permutation of the pairs of assignments *)
let BEAL_CAL_STATE_SWAP_Z_BIJ = prove
 (`!s A st.
        FINITE A
        ==> BIJ (beal_cal_state_swap_z s A)
              (ixprod
                 (beal_packet_assign (beal_cal_state_ix s A)
                                     (beal_cal_state_p st))
                 (beal_packet_assign (beal_cal_state_ix s A)
                                     (beal_cal_state_p st)))
              (ixprod
                 (beal_packet_assign (beal_cal_state_ix s A)
                                     (beal_cal_state_p st))
                 (beal_packet_assign (beal_cal_state_ix s A)
                                     (beal_cal_state_p st)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN
  ASM_MESON_TAC[BEAL_CAL_STATE_SWAP_Z; BEAL_CAL_STATE_SWAP_Z_SWAP_Z]);;

let BEAL_CAL_STATE_SPLICE_REL = prove
 (`!s A st si x x' y y'.
        FINITE A /\
        beal_cone_env_rel
          (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
          si x x' /\
        beal_cone_env_rel
          (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
          si y y'
        ==> beal_cone_env_rel
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              si (beal_cal_state_splice s A x y)
                 (beal_cal_state_splice s A x' y')`,
  REPEAT GEN_TAC THEN
  ASM_SMT_TAC[BEAL_PACKET_ENV_REL; BEAL_CAL_STATE_IX_FINITE;
    BEAL_CAL_STATE_SPLICE; beal_cal_state_ix; TR_BASIC_IN_IXPROD;
    beal_cal_letter; TR_BASIC_IN_IXSUM; BEAL_CAL_STATE_SPLICE_LETTER]);;

let BEAL_CAL_STATE_SWAP_Z_IS_ISO = prove
 (`!s A st.
        FINITE A
        ==> beal_cone_env_is_iso
              (beal_cone_env_prod
                 (beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))
                 (beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st)))
              (beal_cone_env_prod
                 (beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st))
                 (beal_packet_env (beal_cal_state_ix s A)
                                  (beal_cal_state_p st)))
              (beal_cal_state_swap_z s A)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cone_env_is_iso; BEAL_CONE_ENV_PROD;
    BEAL_PACKET_ENV_CARRIER; BEAL_CAL_STATE_IX_FINITE;
    BEAL_CAL_STATE_SWAP_Z_BIJ] THEN
  X_GEN_TAC `si:beal_sector` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
  ASM_SMT_TAC[beal_cal_state_swap_z; TR_BASIC_IXPAIR; BEAL_CONE_ENV_PROD;
    BEAL_CAL_STATE_SPLICE_REL; BEAL_CAL_STATE_SPLICE_SPLICE]);;

(* The X half at a splice (at each coordinate; for all j, n, x, y) *)
let BEAL_CAL_STATE_X_SPLICE = prove
 (`!k s (q:num) A st j (n:num) x y i.
        FINITE A /\ i IN beal_cal_coord (beal_spectral_input_m s)
        ==> beal_cal_state_x k s q A st j n
              (beal_cal_state_splice s A x y) i =
            beal_cal_state_x k s q A st j n x i`,
  ASM_SMT_TAC[beal_cal_state_x; beal_cal_state_primed; RING_SUM_EQ;
    beal_packet_out; BEAL_CAL_STATE_SPLICE_LETTER]);;

(* The Z half at a splice (at each coordinate; for all j, n, x, y) *)
let BEAL_CAL_STATE_Z_SPLICE = prove
 (`!k s (q:num) A st j (n:num) x y i.
        FINITE A /\ i IN beal_cal_coord (beal_spectral_input_m s)
        ==> beal_cal_state_z k s q A st j n
              (beal_cal_state_splice s A x y) i =
            beal_cal_state_z k s q A st j n y i`,
  ASM_SMT_TAC[beal_cal_state_z; beal_cal_state_primed; RING_SUM_EQ;
    beal_packet_out; BEAL_CAL_STATE_SPLICE_LETTER]);;

type_invention_error := false;;
