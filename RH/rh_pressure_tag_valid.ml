(* ========================================================================= *)
(* The semantic invariant of a certificate. Test signals for a tag n with    *)
(* profile f (rh_local_data_test); validity (rh_local_data_tag_valid: the    *)
(* phase of the signal times any test can be inserted into any good weight,  *)
(* giving a balanced weight, in every extension); the easy rules             *)
(* (RH_LOCAL_DATA_TAG_VALID_RENAME, _GOOD, _MONO, _SMUL, _ADD, _MUL,         *)
(* _BOTTOM, _DVD, _FROB): renaming, goodness, monotonicity, scalars, sums,   *)
(* one-sided products, the bottom, divisibility and Frobenius rules.         *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_good.ml, RH/rh_pressure_tag_phase.ml,        *)
(* RH/rh_pressure_bose_basic.ml, RH/rh_pressure_tag_phase_integral.ml,       *)
(* RH/rh_pressure_bose_tap_pl.ml).                                           *)
(*  - That y is a test signal is rh_local_data_test r p D TT n f y: y        *)
(*    vanishes on the labels, is tapped at some convex g, and                *)
(*    n beta + delta <= f P + g (-P) for some delta > 0.                     *)
(*  - Validity is rh_local_data_tag_valid r k p D TT n x f (the systematic   *)
(*    name rh_local_data_valid is the validity of local data,                *)
(*    RH/rh_pressure_tag_data.ml). Its quantification over extensions, test  *)
(*    signals and good weights ranges over valid systems UU with FINITE      *)
(*    rows, rh_bose_embeds r TT UU e, signals y of UU and weights w in       *)
(*    rh_bose_weights k UU; the product with the phase is the product of     *)
(*    that weight ring.                                                      *)
(*  - The multiple of x by a scalar c is ring_mul Sig                        *)
(*    (rh_signal_c r Ls (\l. c)) x (as in RH/rh_pressure_tag_defs.ml, Sig    *)
(*    the signal ring); the zero pair is vec 0; the constant profile is      *)
(*    rh_pl_const c; the infimum of f and g is rh_pl_inf f g; the multiple   *)
(*    of a pair P by p is &p % P; that p as a signal divides x is            *)
(*    ring_divides with ring_of_num.                                         *)
(*  - Characteristic zero, the finiteness of the label set and the           *)
(*    primality of p are ring_char k = 0, FINITE (rh_bose_l TT), prime p; D  *)
(*    is typed (rh_local_data_valid r k p D), systems, signals and weights   *)
(*    are typed.                                                             *)
(*  - Lemmas (prefix RH_TAG_VALID_): RH_TAG_VALID_RENAME_GEN (renaming       *)
(*    without FINITE rows), _ALT (validity with the labels of the extension  *)
(*    replaced by those of the system), _OF_INTEGRAL (validity from integral *)
(*    phases), _EMBEDS_L, _EMBEDS_X, _EMBEDS_HOM (the renaming along an      *)
(*    embedding is a homomorphism of the signal rings; it stands in          *)
(*    RH/rh_pressure_bose_defs.ml), the tactic                               *)
(*    RH_TAG_VALID_L_TAC, _SUB_ADD and the ring identities _MUL_RIGHT_COMM,  *)
(*    _SMUL_COMM, _FROB_RING.                                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_tag_good.ml";;
needs "RH/rh_pressure_tag_phase.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
needs "RH/rh_pressure_tag_phase_integral.ml";;
needs "RH/rh_pressure_bose_tap_pl.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Test signals.                                                             *)
(* ------------------------------------------------------------------------- *)

let rh_local_data_test = new_definition
 `rh_local_data_test (r:A ring) (p:num) (D:(A,B)rh_local_data)
                     (TT:(A)rh_bose) (n:num) (f:pl) (y:idx->(idx->num)->A) <=>
    rh_signal_vanishes r (rh_bose_l TT) y /\
    ?g. rh_bose_tapped r TT y g /\
        ?delta. &0 < delta /\
                !P. &n * rh_local_data_beta p D + delta <=
                    rh_pl_fun f P + rh_pl_fun g (--P)`;;

let RH_LOCAL_DATA_TEST_MONO = prove
 (`!(r:A ring) p (D:(A,B)rh_local_data) TT n f g y.
        rh_local_data_test r p D TT n f y /\ rh_pl_le f g
        ==> rh_local_data_test r p D TT n g y`,
  ASM_SMT_TAC[rh_local_data_test; rh_pl_le]);;

let RH_LOCAL_DATA_TEST_RENAME = prove
 (`!(r:A ring) p (D:(A,B)rh_local_data) TT UU e n f y.
        rh_bose r TT /\ rh_bose r UU /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        rh_local_data_test r p D TT n f y /\ rh_bose_embeds r TT UU e
        ==> rh_local_data_test r p D UU n f
              (rh_signal_rename r (rh_bose_l TT) e y)`,
  ASM_SMT_TAC[rh_local_data_test; rh_bose_embeds; RH_SIGNAL_VANISHES_RENAME; rh_bose_signals;
    RH_BOSE_EMBEDS_TAPPED]);;

let RH_LOCAL_DATA_TEST_SMUL = prove
 (`!(r:A ring) p (D:(A,B)rh_local_data) TT n f y c.
        rh_bose r TT /\ y IN ring_carrier (rh_bose_signals r TT) /\
        c IN ring_carrier r /\ rh_local_data_test r p D TT n f y
        ==> rh_local_data_test r p D TT n f
              (ring_mul (rh_bose_signals r TT) (rh_signal_c r (rh_bose_l TT) (\l. c))
                 y)`,
  ASM_SMT_TAC[rh_local_data_test; rh_bose_signals; RH_SIGNAL_VANISHES_SMUL; RH_BOSE_TAPPED_SMUL]);;

let RH_LOCAL_DATA_TEST_OF_PAIR = prove
 (`!(r:A ring) p (D:(A,B)rh_local_data) TT n a y.
        rh_local_data_test r p D TT n (rh_pair_pl a) y
        ==> ?b. &n * rh_local_data_beta p D < rh_pair_b a + b /\
                rh_bose_taps r TT y (rh_pair_mk (rh_pair_site a) b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_test; rh_bose_tapped] THEN
  STRIP_TAC THEN
  EXISTS_TAC `&n * rh_local_data_beta p (D:(A,B)rh_local_data) + delta -
              rh_pair_b a` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[rh_pl_le] THEN
  ASM_SMT_TAC[RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY; RH_PAIR_APPLY_DEF; VECTOR_NEG_NEG; DOT_RNEG]);;

let RH_LOCAL_DATA_TEST_OF_CONST = prove
 (`!(r:A ring) p (D:(A,B)rh_local_data) TT n c y.
        rh_local_data_test r p D TT n (rh_pl_const c) y
        ==> ?d. &n * rh_local_data_beta p D < c + d /\
                rh_bose_taps r TT y (rh_pair_mk (vec 0) d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `D:(A,B)rh_local_data`; `TT:(A)rh_bose`;
                 `n:num`; `rh_pair_mk (vec 0) c`; `y:idx->(idx->num)->A`]
    RH_LOCAL_DATA_TEST_OF_PAIR) THEN
  REWRITE_TAC[RH_PAIR_MK_PROJ] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[RH_LOCAL_DATA_TEST_MONO; rh_pl_le; RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY;
    RH_PL_CONST_APPLY; DOT_LZERO]);;

let RH_LOCAL_DATA_TEST_MK_CONST = prove
 (`!(r:A ring) p (D:(A,B)rh_local_data) TT n c d y.
        rh_signal_vanishes r (rh_bose_l TT) y /\
        rh_bose_taps r TT y (rh_pair_mk (vec 0) d) /\
        &n * rh_local_data_beta p D < c + d
        ==> rh_local_data_test r p D TT n (rh_pl_const c) y`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_local_data_test] THEN
  EXISTS_TAC `rh_pair_pl (rh_pair_mk (vec 0) d)` THEN
  ASM_SIMP_TAC[RH_BOSE_TAPS_TAPPED] THEN
  EXISTS_TAC `c + d - &n * rh_local_data_beta p (D:(A,B)rh_local_data)` THEN
  REWRITE_TAC[RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY; RH_PL_CONST_APPLY; DOT_LZERO] THEN
  ASM_REAL_ARITH_TAC);;

let RH_LOCAL_DATA_TEST_FROB = prove
 (`!(r:A ring) p (D:(A,B)rh_local_data) TT f g y.
        prime p /\ rh_bose r TT /\ y IN ring_carrier (rh_bose_signals r TT) /\
        rh_local_data_test r p D TT 1 f y /\
        (!P. &p * rh_pl_fun f P <= rh_pl_fun g (&p % P))
        ==> rh_local_data_test r p D TT p g
              (ring_pow (rh_bose_signals r TT) y p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_test] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `h:pl` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `delta:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dl"))))) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_VANISHES_POW; PRIME_IMP_NZ];
    ALL_TAC] THEN
  EXISTS_TAC `rh_pl_rescale h (inv(&p))` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_TAPPED_POW; PRIME_IMP_NZ];
    ALL_TAC] THEN
  EXISTS_TAC `&p * delta` THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; PRIME_IMP_NZ; LT_NZ] THEN
  X_GEN_TAC `P:real^2` THEN
  REMOVE_THEN "dl" (MP_TAC o SPEC `inv(&p) % P:real^2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv(&p) % P:real^2`) THEN
  ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID; REAL_OF_NUM_LT;
    PRIME_IMP_NZ; LT_NZ; RH_PL_RESCALE_APPLY; VECTOR_MUL_RNEG; real_div; REAL_INV_INV] THEN
  REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&p * (&1 * rh_local_data_beta p (D:(A,B)rh_local_data) + delta)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&p * (rh_pl_fun f (inv(&p) % P) + rh_pl_fun h (--(inv(&p) % P)))` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE; REAL_OF_NUM_LT; PRIME_IMP_NZ; LT_NZ] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Validity.                                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_local_data_tag_valid = new_definition
 `rh_local_data_tag_valid (r:A ring) (k:B ring) (p:num)
     (D:(A,B)rh_local_data) (TT:(A)rh_bose) (n:num) (x:idx->(idx->num)->A)
     (f:pl) <=>
    !UU e. rh_bose r UU /\ FINITE (rh_bose_x UU) /\ rh_bose_embeds r TT UU e
           ==> !y. y IN ring_carrier (rh_bose_signals r UU) /\
                   rh_local_data_test r p D UU n f y
                   ==> !w. w IN ring_carrier (rh_bose_weights k UU) /\
                           rh_local_data_good r k p D UU w
                           ==> rh_local_data_balanced r k p D UU
                                 (ring_mul (rh_bose_weights k UU) w
                                    (rh_local_data_phase k (rh_bose_l UU) D n
                                       (ring_mul (rh_bose_signals r UU)
                                          (rh_signal_rename r (rh_bose_l TT) e x)
                                          y)))`;;

let RH_TAG_VALID_RENAME_GEN = prove
 (`!(r:A ring) (k:B ring) p D TT UU e n x f.
        rh_bose r TT /\ rh_bose r UU /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        rh_local_data_tag_valid r k p D TT n x f /\ rh_bose_embeds r TT UU e
        ==> rh_local_data_tag_valid r k p D UU n
              (rh_signal_rename r (rh_bose_l TT) e x) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_tag_valid] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`VV:(A)rh_bose`; `d:idx->idx`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`VV:(A)rh_bose`; `(d:idx->idx) o (e:idx->idx)`]) THEN
  ASM_SMT_TAC[RH_BOSE_EMBEDS_TRANS; RH_SIGNAL_RENAME_RENAME; rh_bose_signals; rh_bose_embeds]);;

let RH_LOCAL_DATA_TAG_VALID_RENAME = prove
 (`!(r:A ring) (k:B ring) p D TT UU e n x f.
        rh_bose r TT /\ rh_bose r UU /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        rh_local_data_tag_valid r k p D TT n x f /\ rh_bose_embeds r TT UU e
        ==> rh_local_data_tag_valid r k p D UU n
              (rh_signal_rename r (rh_bose_l TT) e x) f`,
  MESON_TAC[RH_TAG_VALID_RENAME_GEN]);;

let RH_TAG_VALID_MUL_RIGHT_COMM = GEN_ALL(RING_RULE
 `ring_mul (r:A ring) (ring_mul r a b) u = ring_mul r (ring_mul r a u) b`);;

let RH_LOCAL_DATA_TAG_VALID_GOOD = prove
 (`!(r:A ring) (k:B ring) p D TT n x f y w.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_tag_valid r k p D TT n x f /\
        rh_local_data_test r p D TT n f y /\ rh_local_data_good r k p D TT w
        ==> rh_local_data_good r k p D TT
              (ring_mul (rh_bose_weights k TT) w
                 (rh_local_data_phase k (rh_bose_l TT) D n
                    (ring_mul (rh_bose_signals r TT) x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [rh_local_data_good] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_weights; rh_bose_signals]) THEN
  REWRITE_TAC[rh_bose_weights; rh_bose_signals] THEN
  ABBREV_TAC `Ls = rh_bose_l (TT:(A)rh_bose)` THEN
  ABBREV_TAC `Xs = rh_bose_x (TT:(A)rh_bose)` THEN
  ABBREV_TAC `Ys = rh_bose_x (UU:(A)rh_bose)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_bose_weight_ring (k:B ring) (Ls:idx->bool) (Xs:idx->bool),
                       rh_bose_weight_ring k Ls (Ys:idx->bool))
                      (rh_bose_weight_rename k Ls (e:idx->idx)) /\
    ring_homomorphism (rh_signal_ring (r:A ring) Ls Xs, rh_signal_ring r Ls Ys)
                      (rh_signal_rename r Ls (e:idx->idx))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_WEIGHT_RENAME; RH_SIGNAL_RENAME; rh_bose_embeds];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_LOCAL_DATA_PHASE_IN; RING_HOMOMORPHISM_MUL; RH_LOCAL_DATA_RENAME_PHASE;
    RING_HOMOMORPHISM_IN_CARRIER; RING_MUL; RH_TAG_VALID_MUL_RIGHT_COMM; rh_local_data_tag_valid;
    rh_bose_weights; rh_bose_signals; RH_LOCAL_DATA_TEST_RENAME; RH_LOCAL_DATA_GOOD_MUL;
    RH_LOCAL_DATA_GOOD_RENAME; RH_SIGNAL_VANISHES_MUL_LEFT; rh_bose_embeds; rh_local_data_test]);;

let RH_LOCAL_DATA_TAG_VALID_MONO = prove
 (`!(r:A ring) (k:B ring) p D TT n x f g.
        rh_local_data_tag_valid r k p D TT n x f /\ rh_pl_le g f
        ==> rh_local_data_tag_valid r k p D TT n x g`,
  ASM_SMT_TAC[rh_local_data_tag_valid; RH_LOCAL_DATA_TEST_MONO]);;

let RH_TAG_VALID_SMUL_COMM = GEN_ALL(RING_RULE
 `ring_mul (r:A ring) (ring_mul r c x) y = ring_mul r x (ring_mul r c y)`);;

let RH_TAG_VALID_ALT = prove
 (`!(r:A ring) (k:B ring) p D TT n x f.
        rh_local_data_tag_valid r k p D TT n x f <=>
        !UU e y w.
           rh_bose r UU /\ FINITE (rh_bose_x UU) /\ rh_bose_embeds r TT UU e /\
           y IN ring_carrier (rh_signal_ring r (rh_bose_l TT) (rh_bose_x UU)) /\
           rh_local_data_test r p D UU n f y /\
           w IN ring_carrier (rh_bose_weight_ring k (rh_bose_l TT) (rh_bose_x UU)) /\
           rh_local_data_good r k p D UU w
           ==> rh_local_data_balanced r k p D UU
                 (ring_mul (rh_bose_weight_ring k (rh_bose_l TT) (rh_bose_x UU)) w
                    (rh_local_data_phase k (rh_bose_l TT) D n
                       (ring_mul (rh_signal_ring r (rh_bose_l TT) (rh_bose_x UU))
                          (rh_signal_rename r (rh_bose_l TT) e x) y)))`,
  ASM_SMT_TAC[rh_local_data_tag_valid; rh_bose_embeds;
    rh_bose_weights; rh_bose_signals]);;

let RH_TAG_VALID_EMBEDS_L = prove
 (`!(r:A ring) TT UU e.
        rh_bose_embeds r TT UU e ==> rh_bose_l UU = rh_bose_l TT`,
  SIMP_TAC[rh_bose_embeds]);;

let RH_TAG_VALID_L_TAC (uu:term) (tt:term) =
  let l = `rh_bose_l:(A)rh_bose->idx->bool` in
  SUBGOAL_THEN (mk_eq(mk_comb(l,uu),mk_comb(l,tt)))
    (fun th -> REWRITE_TAC[th; rh_bose_signals; rh_bose_weights]) THENL
  [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RH_TAG_VALID_EMBEDS_L); ALL_TAC];;

let RH_LOCAL_DATA_TAG_VALID_SMUL = prove
 (`!(r:A ring) (k:B ring) p D TT n x f c.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\ c IN ring_carrier r /\
        rh_local_data_tag_valid r k p D TT n x f
        ==> rh_local_data_tag_valid r k p D TT n
              (ring_mul (rh_bose_signals r TT) (rh_signal_c r (rh_bose_l TT) (\l. c))
                 x) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_local_data_tag_valid] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `y:idx->(idx->num)->A` THEN STRIP_TAC THEN
  X_GEN_TAC `w:idx->(idx->num)->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `D:(A,B)rh_local_data`; `UU:(A)rh_bose`;
                 `n:num`; `f:pl`; `y:idx->(idx->num)->A`; `c:A`]
    RH_LOCAL_DATA_TEST_SMUL) THEN
  ASM_SMT_TAC[rh_local_data_tag_valid; RH_TAG_VALID_EMBEDS_HOM; RH_TAG_VALID_EMBEDS_L;
    RH_BOSE_SIGNAL_C_IN; RING_HOMOMORPHISM_MUL; RH_SIGNAL_RENAME_C; RING_HOMOMORPHISM_IN_CARRIER;
    RH_TAG_VALID_SMUL_COMM; RING_MUL; rh_bose_signals]);;

let RH_LOCAL_DATA_TAG_VALID_ADD = prove
 (`!(r:A ring) (k:B ring) p D TT n x y f g.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        rh_local_data_tag_valid r k p D TT n x f /\
        rh_local_data_tag_valid r k p D TT n y g
        ==> rh_local_data_tag_valid r k p D TT n
              (ring_add (rh_bose_signals r TT) x y) (rh_pl_inf f g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_local_data_tag_valid] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `eta_r:idx->(idx->num)->A` THEN STRIP_TAC THEN
  X_GEN_TAC `w:idx->(idx->num)->B` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_local_data_test (r:A ring) p (D:(A,B)rh_local_data) UU n f eta_r /\
    rh_local_data_test r p D UU n g eta_r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_TEST_MONO; rh_pl_le; RH_PL_INF_APPLY];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TAG_VALID_EMBEDS_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TAG_VALID_EMBEDS_L) THEN
  UNDISCH_TAC `rh_local_data_tag_valid (r:A ring) (k:B ring) p D TT n y g` THEN
  REWRITE_TAC[rh_local_data_tag_valid] THEN
  DISCH_THEN(MP_TAC o SPECL [`UU:(A)rh_bose`; `e:idx->idx`]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_local_data_test]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_ADD_RDISTRIB; RING_HOMOMORPHISM_IN_CARRIER;
    RH_LOCAL_DATA_PHASE_ADD; RING_MUL; RH_SIGNAL_VANISHES_MUL_LEFT; RH_LOCAL_DATA_PHASE_IN;
    RING_MUL_ASSOC; rh_bose_signals; rh_bose_weights; RH_LOCAL_DATA_TAG_VALID_GOOD;
    RH_TAG_VALID_RENAME_GEN]);;

let RH_LOCAL_DATA_TAG_VALID_MUL = prove
 (`!(r:A ring) (k:B ring) p D TT n x y c.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        rh_local_data_tag_valid r k p D TT n x (rh_pl_const c) /\
        rh_bose_taps r TT y (vec 0)
        ==> rh_local_data_tag_valid r k p D TT n
              (ring_mul (rh_bose_signals r TT) x y) (rh_pl_const c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_local_data_tag_valid] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `eta_r:idx->(idx->num)->A` THEN STRIP_TAC THEN
  X_GEN_TAC `w:idx->(idx->num)->B` THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o
    MATCH_MP RH_LOCAL_DATA_TEST_OF_CONST) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TAG_VALID_EMBEDS_HOM) THEN
  SUBGOAL_THEN
   `rh_local_data_test (r:A ring) p (D:(A,B)rh_local_data) UU n (rh_pl_const c)
      (ring_mul (rh_bose_signals r UU)
         (rh_signal_rename r (rh_bose_l (TT:(A)rh_bose)) (e:idx->idx) y) eta_r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_LOCAL_DATA_TEST_MK_CONST THEN EXISTS_TAC `d:real` THEN
    MP_TAC(ISPECL [`r:A ring`; `UU:(A)rh_bose`;
                   `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (e:idx->idx)
                      (y:idx->(idx->num)->A)`;
                   `eta_r:idx->(idx->num)->A`; `vec 0:real^2`; `&0`; `d:real`]
      RH_BOSE_TAPS_MUL_RULE) THEN
    ASM_SMT_TAC[rh_local_data_test; RH_BOSE_PAIR_MK_ZERO; RH_BOSE_EMBEDS_TAPS;
      RH_SIGNAL_VANISHES_MUL_LEFT; RING_HOMOMORPHISM_IN_CARRIER; rh_bose_signals];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_local_data_tag_valid; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER;
    RING_MUL; RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic rules.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_TAG_VALID_OF_INTEGRAL = prove
 (`!(r:A ring) (k:B ring) p D TT n x f.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        (!UU e eta_r.
           rh_bose r UU /\ FINITE (rh_bose_x UU) /\ rh_bose_embeds r TT UU e /\
           eta_r IN ring_carrier (rh_signal_ring r (rh_bose_l TT) (rh_bose_x UU)) /\
           rh_signal_vanishes r (rh_bose_l TT) eta_r
           ==> rh_local_data_integral r k p D (rh_bose_l TT)
                 (rh_local_data_phase k (rh_bose_l TT) D n
                    (ring_mul (rh_signal_ring r (rh_bose_l TT) (rh_bose_x UU))
                       (rh_signal_rename r (rh_bose_l TT) e x) eta_r)))
        ==> rh_local_data_tag_valid r k p D TT n x f`,
  ASM_SMT_TAC[rh_local_data_tag_valid; rh_local_data_test; RH_TAG_VALID_EMBEDS_HOM;
    RH_TAG_VALID_EMBEDS_L; RH_LOCAL_DATA_GOOD_BALANCED; RH_LOCAL_DATA_GOOD_MUL; RING_MUL;
    RH_LOCAL_DATA_PHASE_IN; RING_HOMOMORPHISM_IN_CARRIER; rh_bose_signals; rh_bose_weights]);;

let RH_LOCAL_DATA_TAG_VALID_BOTTOM = prove
 (`!(r:A ring) (k:B ring) p D TT x f.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\
        x IN ring_carrier (rh_bose_signals r TT)
        ==> rh_local_data_tag_valid r k p D TT 0 x f`,
  ASM_SMT_TAC[RH_TAG_VALID_OF_INTEGRAL; RH_LOCAL_DATA_INTEGRAL_PHASE_UNSCALED;
    RH_TAG_VALID_EMBEDS_HOM; RH_TAG_VALID_EMBEDS_L; RING_MUL; RH_SIGNAL_VANISHES_MUL_LEFT;
    RING_HOMOMORPHISM_IN_CARRIER; rh_bose_signals]);;

let RH_LOCAL_DATA_TAG_VALID_DVD = prove
 (`!(r:A ring) (k:B ring) p D TT n x f.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        ring_divides (rh_bose_signals r TT)
          (ring_of_num (rh_bose_signals r TT) p) x /\
        n <= p
        ==> rh_local_data_tag_valid r k p D TT n x f`,
  ASM_SMT_TAC[RH_TAG_VALID_OF_INTEGRAL; RH_LOCAL_DATA_INTEGRAL_PHASE_DIVISIBLE;
    RH_TAG_VALID_EMBEDS_HOM; RH_TAG_VALID_EMBEDS_L; RING_MUL; RH_SIGNAL_VANISHES_MUL_LEFT;
    RING_DIVIDES_RMUL; RING_DIVIDES_HOMOMORPHIC_IMAGE; rh_bose_signals;
    RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_RING_OF_NUM]);;

let RH_TAG_VALID_SUB_ADD = prove
 (`!(r:A ring) x z.
        x IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_add r (ring_sub r x z) z = x`,
  REPEAT GEN_TAC THEN CONV_TAC RING_RULE);;

let RH_TAG_VALID_FROB_RING = GEN_ALL(RING_RULE
 `ring_mul (r:A ring) (ring_mul r w (ring_mul r a b)) c =
  ring_mul r (ring_mul r w a) (ring_mul r c b)`);;

let RH_TAG_VALID_EMBEDS_X = prove
 (`!(r:A ring) TT UU e.
        rh_bose_embeds r TT UU e
        ==> !x. x IN rh_bose_x TT ==> e x IN rh_bose_x UU`,
  SIMP_TAC[rh_bose_embeds]);;

let RH_LOCAL_DATA_TAG_VALID_FROB = prove
 (`!(r:A ring) (k:B ring) p D TT x z f g.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        rh_local_data_tag_valid r k p D TT p z g /\
        ring_divides (rh_bose_signals r TT)
          (ring_of_num (rh_bose_signals r TT) p)
          (ring_sub (rh_bose_signals r TT)
             (ring_pow (rh_bose_signals r TT) x p) z) /\
        (!P. &p * rh_pl_fun f P <= rh_pl_fun g (&p % P))
        ==> rh_local_data_tag_valid r k p D TT 1 x f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_local_data_tag_valid (r:A ring) (k:B ring) p D TT p
      (ring_pow (rh_bose_signals r TT) x p) g`
  MP_TAC THENL
   [MATCH_MP_TAC RH_LOCAL_DATA_TAG_VALID_MONO THEN
    EXISTS_TAC `rh_pl_inf g g` THEN
    ASM_SMT_TAC[rh_pl_le; RH_PL_INF_APPLY; RH_TAG_VALID_SUB_ADD;
      RING_POW; RH_LOCAL_DATA_TAG_VALID_ADD; RING_SUB; RH_LOCAL_DATA_TAG_VALID_DVD];
    ALL_TAC] THEN
  REWRITE_TAC[rh_local_data_tag_valid] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `eta_r:idx->(idx->num)->A` THEN STRIP_TAC THEN
  X_GEN_TAC `w:idx->(idx->num)->B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`UU:(A)rh_bose`; `e:idx->idx`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_pow (rh_bose_signals r UU) (eta_r:idx->(idx->num)->A) p`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_POW; RH_LOCAL_DATA_TEST_FROB]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_local_data_test]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TAG_VALID_EMBEDS_HOM) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_mul (rh_bose_signals r UU)
          (rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (e:idx->idx) x) eta_r` THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_mul (rh_bose_weights k UU) w
      (ring_mul (rh_bose_weights k UU)
         (rh_local_data_phase k (rh_bose_l UU) (D:(A,B)rh_local_data) 1
            (u:idx->(idx->num)->A))
         (rh_local_data_phase k (rh_bose_l UU) D p
            (ring_neg (rh_bose_signals (r:A ring) UU)
               (ring_pow (rh_bose_signals r UU) u p))))`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_INTEGRAL_PHASE_FROB; RH_TAG_VALID_EMBEDS_L; RING_MUL;
     RH_LOCAL_DATA_GOOD_MUL; rh_bose_signals; rh_bose_weights; RING_NEG; RING_POW;
     RH_LOCAL_DATA_PHASE_IN; RING_HOMOMORPHISM_IN_CARRIER; RH_SIGNAL_VANISHES_MUL_LEFT];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_signals; rh_bose_weights]) THEN
  REWRITE_TAC[rh_bose_signals; rh_bose_weights] THEN
  ASM_SMT_TAC[RING_MUL; RING_POW; RING_HOMOMORPHISM_POW; RING_MUL_POW;
    RH_TAG_VALID_FROB_RING; RH_LOCAL_DATA_PHASE_MUL_NEG; RH_SIGNAL_VANISHES_POW;
    RING_MUL_RID; RING_HOMOMORPHISM_IN_CARRIER; RING_NEG; RH_LOCAL_DATA_PHASE_IN;
      RH_SIGNAL_VANISHES_MUL_LEFT]);;
