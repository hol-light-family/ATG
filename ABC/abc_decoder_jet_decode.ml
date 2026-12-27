(* ========================================================================= *)
(* Reading probe identities from jets on a product of orbits (paper,         *)
(* section 6). The input packets factor through coefficient rows by the      *)
(* frame data (abc_decoder_frame_data of ABC/abc_decoder_packet_frame.ml);   *)
(* a used joint coefficient spends only the aperture in a good channel and   *)
(* at most the ambient Carnot cutoff in a bad channel (the budget,           *)
(* ABC_DECODER_JOINT_BUDGET), and the test monomials are cheap in Carnot     *)
(* degree. Hence the inflation criterion of ABC/abc_decoder_inflate.ml       *)
(* applies to probe residuals of small per-channel degree and high order at  *)
(* the packet centers (ABC_DECODER_READ_JETS).                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - That of ABC/abc_decoder_packet_frame.ml (orbits as functions point,     *)
(*   frames as functions frame with abc_decoder_frame_data) and of           *)
(*   ABC/abc_decoder_inflate.ml. The channel variables are pairs             *)
(*   (j,v) : num#((num#num)#num) (j < n, v a slot); polynomials in them are  *)
(*   computed in poly_ring (integer_mod_ring p) over the whole type and      *)
(*   typed by membership in poly_ring over the set                           *)
(*   (the j < n) CROSS abc_decoder_slot s.                                   *)
(* - The Carnot weight of the channel i is abc_decoder_channel_wt p i (n is  *)
(*   not an argument); ABC_DECODER_WEIGHT_CHANNEL_WT gives the weight of a   *)
(*   monomial m for it, with the part of m in the channel written out as     *)
(*   \v. m(i,v).                                                             *)
(* - A probe residual is abc_decoder_residual p s n point q g radius f (n is *)
(*   an explicit argument): the first conjunct is the typing of f, a         *)
(*   polynomial over integer_mod_ring p in the channel variables, then the   *)
(*   degree in each channel i < n and the high order (abc_witt_high) through *)
(*   radius after blockwise substitution of the points.                      *)
(* - In ABC_DECODER_READ_JETS the inflated matrix is abc_decoder_inflate     *)
(*   with addr and incl the identity I (the elements of the ambient set and  *)
(*   of the aperture are the exponent vectors themselves); the families over *)
(*   the channels are the cartesian_product of the ambient set over the      *)
(*   j < n. The typing is explicit (finite rows, entries in the carrier,     *)
(*   polynomial entries of FF in the channel variables, g j in the group);   *)
(*   P j = frame (g j) is entrywise on the index sets.                       *)
(* - Lemmas of the proof: ABC_DECODER_SUBST_MATRIX_POINT,                    *)
(*   ABC_DECODER_JOINT_BUDGET, ABC_DECODER_SUPPORT_TESTED and the families   *)
(*   ABC_DECODER_JET_..., ABC_DECODER_IN_BLOCKS_... .                        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_inflate.ml";;
needs "ABC/abc_decoder_packet_frame.ml";;
needs "ABC/abc_witt_weights_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Per-channel Carnot weight.                                                *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_channel_wt = new_definition
 `abc_decoder_channel_wt (p:num) (i:num) (x:num#((num#num)#num)) =
        if FST x = i then abc_decoder_carnot p (SND x) else &0`;;

let ABC_DECODER_WEIGHT_CHANNEL_WT = prove
 (`!p n i (m:num#((num#num)#num)->num).
        i < n /\ FINITE(monomial_vars m) /\
        (!j v. ~(j < n) ==> m(j,v) = 0)
        ==> abc_witt_weight (abc_decoder_channel_wt p i) m =
            abc_witt_weight (abc_decoder_carnot p) (\v. m(i,v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < n}`; `abc_decoder_channel_wt p i`;
                 `m:num#((num#num)#num)->num`]
    ABC_DECODER_WEIGHT_EQ_SUM_CURRY) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[abc_decoder_channel_wt] THEN
  TRANS_TAC EQ_TRANS `sum {j:num | j < n} (\j. if j = i then abc_witt_weight
    (abc_decoder_carnot p) (\v. (m:num#((num#num)#num)->num)(i,v)) else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[ETA_AX; ABC_WITT_WEIGHT_ZERO];
    ASM_SIMP_TAC[SUM_DELTA; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Residuals.                                                                *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_residual = new_definition
 `abc_decoder_residual (p:num) (s:num) (n:num)
    (point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int)
    (q:num) (g:num->num->num->int) (radius:real)
    (f:(num#((num#num)#num)->num)->int) <=>
   f IN ring_carrier(poly_ring (integer_mod_ring p)
                       ({j | j < n} CROSS abc_decoder_slot s)) /\
   (!i. i < n
        ==> abc_witt_deg (integer_mod_ring p) (abc_decoder_channel_wt p i)
              (&s pow 2 * &q * &p pow (s - 1)) f) /\
   abc_witt_high (integer_mod_ring p) (\x. abc_decoder_small_wt p (SND x))
     radius (abc_decoder_in_blocks (integer_mod_ring p) (\j. point (g j)) f)`;;

(* ------------------------------------------------------------------------- *)
(* Reading the probe identities.                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_SUBST_MATRIX_POINT = prove
 (`!p s point q g.
        abc_decoder_orbit p s point /\
        g IN group_carrier(abc_decoder_g s integer_ring)
        ==> abc_decoder_subst_matrix (integer_mod_ring p)
              (abc_decoder_ambient p s q) I
              (\x. if x IN abc_decoder_slot s then point g x
                   else poly_0 (integer_mod_ring p)) =
            abc_decoder_orbit_point_mat p s point q g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_decoder_subst_matrix; abc_decoder_orbit_point_mat;
              RMATRIX_RESTRICTION_EQ; I_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:(num#num)#num->num`; `m':(num#num)#num->num`] THEN
  STRIP_TAC THEN
  AP_THM_TAC THEN ASM_SMT_TAC[POLY_EXTEND_EQ; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING;
    RING_1; ABC_DECODER_AMBIENT_VARS; FINITE_SUBSET; FINITE_ABC_DECODER_SLOT;
    ABC_DECODER_INFLATE_IN_POLY_UNIV; POLY_RING_IMP_POLYNOMIAL;
    ABC_DECODER_ORBIT_POINT_IN]);;

let ABC_DECODER_IN_BLOCKS_EQ = prove
 (`!(r:A ring) (u:I->bool) (sl:X->bool) (f1:I->X->(X->num)->A) f2 h.
        (!j x. j IN u /\ x IN sl ==> f1 j x = f2 j x) /\
        h IN ring_carrier(poly_ring r (u CROSS sl))
        ==> abc_decoder_in_blocks r f1 h = abc_decoder_in_blocks r f2 h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_DECODER_IN_BLOCKS_ALT] THEN
  ASM_SMT_TAC[POLY_EXTEND_EQ; IN_CROSS; tr_mv_polynomial_rename; POLY_EXTEND]);;

let ABC_DECODER_JOINT_BUDGET = prove
 (`!p s q a beta n (J:num->bool) v.
        prime p /\ &0 <= a /\ J SUBSET {j | j < n} /\
        &(CARD J) <= beta * &n /\
        v IN cartesian_product {j | j < n} (\j. abc_decoder_ambient p s q) /\
        (!j. j < n /\ ~(j IN J)
             ==> abc_witt_weight (abc_decoder_small_wt p) (v j) <=
                 a * &q * &p pow (s - 1))
        ==> abc_witt_weight (\x. abc_decoder_small_wt p (SND x))
              (abc_decoder_joint {j | j < n} I v) <=
            (a + beta * (&4 * &s pow 2)) * &n * &q * &p pow (s - 1)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; IN_ELIM_THM]) THEN
  REWRITE_TAC[abc_decoder_joint] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_WEIGHT_JOIN_ADD_EQUIV o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; I_O_ID] THEN
    ASM_SMT_TAC[FINITE_SUBSET; FINITE_ABC_DECODER_SLOT; ABC_DECODER_AMBIENT_VARS];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[I_O_ID; ETA_AX] THEN
  ABBREV_TAC `aa = a * &q * &p pow (s - 1)` THEN
  ABBREV_TAC `cu = &4 * &s pow 2 * &q * &p pow (s - 1)` THEN
  SUBGOAL_THEN `&0 <= aa /\ &0 <= cu` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {j | j < (n:num)} (\j. aa + (if j IN J then cu else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `cu:real` THEN CONJ_TAC THENL
       [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      EXPAND_TAC "cu" THEN
      TRANS_TAC REAL_LE_TRANS
       `abc_witt_weight (abc_decoder_carnot p) ((v:num->(num#num)#num->num)
           j)` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[ABC_DECODER_WEIGHT_SMALL_WT_LE; ABC_DECODER_AMBIENT_VARS];
        SUBGOAL_THEN `(v:num->(num#num)#num->num) j IN abc_decoder_ambient p s
            q`
        MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[abc_decoder_ambient; IN_ELIM_THM] THEN REAL_ARITH_TAC];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT;
    GSYM SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN `{x | x IN {j | j < n} /\ x IN J} = (J:num->bool)`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(J:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST] THEN
  SUBGOAL_THEN `&(CARD(J:num->bool)) * cu <= (beta * &n) * cu` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["aa"; "cu"] THEN REAL_ARITH_TAC);;

let ABC_DECODER_JET_TEST_MONO = prove
 (`!p s q a n (b:num->(num#num)#num->num).
        b IN cartesian_product {j | j < n} (\j. abc_decoder_aperture p s q a)
        ==> abc_decoder_test_monomial (integer_mod_ring p) {j | j < n} I I b =
            tr_mv_polynomial_monomial (integer_mod_ring p)
              (abc_decoder_join_add_equiv {j | j < n} b)
              (ring_1 (integer_mod_ring p))`,
  REWRITE_TAC[abc_decoder_test_monomial; abc_decoder_joint; I_O_ID]);;

let ABC_DECODER_JET_TEST_IN = prove
 (`!p s q a n (b:num->(num#num)#num->num).
        b IN cartesian_product {j | j < n} (\j. abc_decoder_aperture p s q a)
        ==> abc_decoder_test_monomial (integer_mod_ring p) {j | j < n} I I b IN
            ring_carrier(poly_ring (integer_mod_ring p)
                           ({j | j < n} CROSS abc_decoder_slot s))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_DECODER_JET_TEST_MONO] THEN
  MATCH_MP_TAC TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING THEN
  REWRITE_TAC[RING_1] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; IN_ELIM_THM]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_INFLATE_JOIN_FINITE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[FINITE_SUBSET; FINITE_ABC_DECODER_SLOT; ABC_DECODER_APERTURE_VARS];
    REWRITE_TAC[SUBSET; IN_CROSS_FST_SND; IN_ELIM_THM;
                monomial_vars; abc_decoder_join_add_equiv] THEN
    X_GEN_TAC `z:num#((num#num)#num)` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `s:num`; `q:num`; `a:real`;
                   `(b:num->(num#num)#num->num) (FST(z:num#((num#num)#num)))`]
      ABC_DECODER_APERTURE_VARS) THEN
    ASM_SIMP_TAC[SUBSET; monomial_vars; IN_ELIM_THM]]);;

let ABC_DECODER_SUPPORT_TESTED = prove
 (`!p s q a n b (h:(num#((num#num)#num)->num)->int).
        prime p /\ a <= &1 /\
        b IN cartesian_product {j | j < n}
               (\j. abc_decoder_aperture p s q a) /\
        h IN ring_carrier(poly_ring (integer_mod_ring p)
                            ({j | j < n} CROSS abc_decoder_slot s)) /\
        (!i. i < n
             ==> abc_witt_deg (integer_mod_ring p) (abc_decoder_channel_wt p i)
                   (&s pow 2 * &q * &p pow (s - 1)) h)
        ==> !m. ~(poly_mul (integer_mod_ring p)
                    (abc_decoder_test_monomial (integer_mod_ring p)
                       {j | j < n} I I b) h m = ring_0 (integer_mod_ring p))
                ==> ?v. v IN cartesian_product {j | j < n}
                               (\j. abc_decoder_ambient p s q) /\
                        m = abc_decoder_joint {j | j < n} I v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `tb = abc_decoder_test_monomial (integer_mod_ring p) {j | j < (n:num)} I I
           (b:num->(num#num)#num->num)` THEN
  SUBGOAL_THEN
   `tb IN ring_carrier(poly_ring (integer_mod_ring p)
                         ({j | j < (n:num)} CROSS abc_decoder_slot s))`
  ASSUME_TAC THENL
   [EXPAND_TAC "tb" THEN ASM_SIMP_TAC[ABC_DECODER_JET_TEST_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul (integer_mod_ring p) tb h IN
    ring_carrier(poly_ring (integer_mod_ring p)
                   ({j | j < (n:num)} CROSS abc_decoder_slot s))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; POLY_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> abc_witt_deg (integer_mod_ring p) (abc_decoder_channel_wt p i)
              (&s pow 2 * &q * &p pow (s - 1) +
               &s pow 2 * &q * &p pow (s - 1))
              (poly_mul (integer_mod_ring p) tb h)`
  (LABEL_TAC "degtbh") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC ABC_WITT_DEG_MUL THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL];
      ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL];
      ALL_TAC;
      ASM_SIMP_TAC[]] THEN
    EXPAND_TAC "tb" THEN
    MP_TAC(SPEC_ALL ABC_DECODER_JET_TEST_MONO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC ABC_WITT_DEG_MONOMIAL THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; IN_ELIM_THM]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_WEIGHT_CHANNEL_WT o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ABC_DECODER_INFLATE_JOIN_FINITE THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_SMT_TAC[FINITE_SUBSET; FINITE_ABC_DECODER_SLOT; ABC_DECODER_APERTURE_VARS];
        SIMP_TAC[abc_decoder_join_add_equiv; IN_ELIM_THM]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ABC_DECODER_CURRY_JOIN_ADD_EQUIV; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ABC_DECODER_APERTURE_CARNOT_LE];
    ALL_TAC] THEN
  X_GEN_TAC `m:num#((num#num)#num)->num` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(monomial_vars (m:num#((num#num)#num)->num)) /\
    monomial_vars m SUBSET ({j | j < (n:num)} CROSS abc_decoder_slot s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_POLY_RING_CARRIER; ring_polynomial; ring_powerseries; INFINITE;
     poly_vars; IN_UNIONS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j x. ~(j < n) ==> (m:num#((num#num)#num)->num) (j,x) = 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `monomial_vars (m:num#((num#num)#num)->num) SUBSET
      ({j | j < (n:num)} CROSS abc_decoder_slot s)` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_CROSS];
    ALL_TAC] THEN
  EXISTS_TAC `RESTRICTION {j:num | j < n}
                (\i x. (m:num#((num#num)#num)->num) (i,x))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_CARTESIAN_PRODUCT; REWRITE_RULE[IN]
       RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
    REWRITE_TAC[abc_decoder_ambient; IN_ELIM_THM] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `monomial_vars (m:num#((num#num)#num)->num) SUBSET
        ({j | j < (n:num)} CROSS abc_decoder_slot s)` THEN
      REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
      ASM_SMT_TAC[IN_CROSS];
      ALL_TAC] THEN
    ASM_SMT_TAC[abc_witt_deg; abc_witt_on_supp; ABC_DECODER_WEIGHT_CHANNEL_WT; REAL_LE_MUL;
      REAL_POW_LE];
    ALL_TAC] THEN
  REWRITE_TAC[abc_decoder_joint; I_O_ID] THEN
  CONV_TAC SYM_CONV THEN
  REWRITE_TAC[FUN_EQ_THM; abc_decoder_join_add_equiv; IN_ELIM_THM;
              RESTRICTION] THEN
  ASM_SMT_TAC[]);;

let ABC_DECODER_JET_POLY_MUL_IN = prove
 (`!(r:A ring) (s:W->bool) x y.
        x IN ring_carrier(poly_ring r s) /\ y IN ring_carrier(poly_ring r s)
        ==> poly_mul r x y IN ring_carrier(poly_ring r s)`,
  MESON_TAC[RING_MUL; POLY_RING_CLAUSES]);;

let ABC_DECODER_IN_BLOCKS_MUL = prove
 (`!(r:A ring) (f:I->X->(X->num)->A) x y.
        ring_polynomial r x /\ ring_polynomial r y
        ==> abc_decoder_in_blocks r f (poly_mul r x y) =
            poly_mul r (abc_decoder_in_blocks r f x)
                       (abc_decoder_in_blocks r f y)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; ABC_DECODER_IN_BLOCKS_HOM;
    ABC_DECODER_INFLATE_IN_POLY_UNIV; POLY_RING_CLAUSES]);;

let ABC_DECODER_IN_BLOCKS_POLY = prove
 (`!(r:A ring) (f:I->X->(X->num)->A) x.
        ring_polynomial r (abc_decoder_in_blocks r f x)`,
  REWRITE_TAC[GSYM ABC_DECODER_INFLATE_IN_POLY_UNIV; ABC_DECODER_IN_BLOCKS_ALT;
      POLY_EXTEND]);;

let ABC_DECODER_READ_JETS = prove
 (`!p s point q a frame (beta:real) (radius:real) n
    (g:num->num->num->int) (rows:R->bool) (cols:C->bool)
    (FF:C->R->(num#((num#num)#num)->num)->int) (S:R->C->int)
    (target:C->C->int)
    (P:num->((num#num)#num->num)->((num#num)#num->num)->int) J.
        abc_decoder_orbit p s point /\
        abc_decoder_frame_data p s point q a frame /\
        &0 <= a /\ a <= &1 /\
        (a + beta * (&4 * &s pow 2)) * &n * &q * &p pow (s - 1) <= radius /\
        (!j. j < n ==> g j IN group_carrier(abc_decoder_g s integer_ring)) /\
        FINITE rows /\
        (!d e. d IN cols /\ e IN rows
               ==> FF d e IN ring_carrier(poly_ring (integer_mod_ring p)
                               ({j | j < n} CROSS abc_decoder_slot s))) /\
        (!e d. e IN rows /\ d IN cols
               ==> S e d IN ring_carrier(integer_mod_ring p)) /\
        (!d d'. d IN cols /\ d' IN cols
                ==> target d d' IN ring_carrier(integer_mod_ring p)) /\
        (!j v b. j < n /\ v IN abc_decoder_ambient p s q /\
                 b IN abc_decoder_aperture p s q a
                 ==> P j v b IN ring_carrier(integer_mod_ring p)) /\
        J SUBSET {j | j < n} /\ &(CARD J) <= beta * &n /\
        (!j v b. j < n /\ ~(j IN J) /\ v IN abc_decoder_ambient p s q /\
                 b IN abc_decoder_aperture p s q a
                 ==> P j v b = frame (g j) v b) /\
        (!d d'. d IN cols /\ d' IN cols
                ==> abc_decoder_residual p s n point q g radius
                      (poly_sub (integer_mod_ring p)
                         (rmatrix_mul (poly_ring (integer_mod_ring p)
                                          (:num#((num#num)#num)))
                            cols rows cols FF
                            (rmatrix_map (poly_const (integer_mod_ring p))
                               rows cols S) d d')
                         (poly_const (integer_mod_ring p) (target d d'))))
        ==> rmatrix_mul (integer_mod_ring p)
              (cartesian_product {j | j < n}
                 (\j. abc_decoder_aperture p s q a) CROSS cols)
              (cartesian_product {j | j < n}
                 (\j. abc_decoder_ambient p s q) CROSS rows)
              (cartesian_product {j | j < n}
                 (\j. abc_decoder_aperture p s q a) CROSS cols)
              (abc_decoder_inflate (integer_mod_ring p) {j | j < n}
                 (abc_decoder_aperture p s q a) (abc_decoder_ambient p s q)
                 cols rows I I FF)
              (tr_matrix_kronecker (integer_mod_ring p)
                 (cartesian_product {j | j < n}
                    (\j. abc_decoder_ambient p s q))
                 (cartesian_product {j | j < n}
                    (\j. abc_decoder_aperture p s q a))
                 rows cols
                 (tr_matrix_approx_pi_kronecker (integer_mod_ring p)
                    {j | j < n} (\j. abc_decoder_ambient p s q)
                    (\j. abc_decoder_aperture p s q a) P)
                 S) =
            tr_matrix_kronecker (integer_mod_ring p)
              (cartesian_product {j | j < n}
                 (\j. abc_decoder_aperture p s q a))
              (cartesian_product {j | j < n}
                 (\j. abc_decoder_aperture p s q a))
              cols cols
              (tr_matrix_approx_pi_kronecker (integer_mod_ring p)
                 {j | j < n} (\j. abc_decoder_aperture p s q a)
                 (\j. abc_decoder_aperture p s q a)
                 (\j. rmatrix_mul (integer_mod_ring p)
                        (abc_decoder_aperture p s q a)
                        (abc_decoder_ambient p s q)
                        (abc_decoder_aperture p s q a)
                        (abc_decoder_test_proj p s q a) (P j)))
              target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(LABEL_TAC "resid") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_DECODER_ORBIT_IMP) THEN
  UNDISCH_TAC `abc_decoder_frame_data p s point q a frame` THEN
  REWRITE_TAC[abc_decoder_frame_data] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fr")
    (CONJUNCTS_THEN2 (LABEL_TAC "li") (LABEL_TAC "lift")))) THEN
  SUBGOAL_THEN
   `?Q. !j. j < n
            ==> (Q:num->((num#num)#num->num)->((num#num)#num->num)->int) j IN
                  rmatrix (integer_mod_ring p) (abc_decoder_ambient p s q)
                    (abc_decoder_aperture p s q a) /\
                RESTRICTION (abc_decoder_ambient p s q)
                  (\v. RESTRICTION (abc_decoder_aperture p s q a)
                         (\b.
                             (P:num->((num#num)#num->num)->((num#num)#num->num)->int)
                            j v b)) =
                rmatrix_mul (integer_mod_ring p) (abc_decoder_ambient p s q)
                  (abc_decoder_ambient p s q) (abc_decoder_aperture p s q a)
                  (abc_decoder_orbit_point_mat p s point q (g j)) (Q j) /\
                (RESTRICTION (abc_decoder_ambient p s q)
                   (\v. RESTRICTION (abc_decoder_aperture p s q a)
                          (\b. P j v b)) =
                 frame (g j)
                 ==> !v b. v IN abc_decoder_ambient p s q /\
                           b IN abc_decoder_aperture p s q a /\
                           a * &q * &p pow (s - 1) <
                           abc_witt_weight (abc_decoder_small_wt p) v
                           ==> Q j v b = ring_0 (integer_mod_ring p))`
  (X_CHOOSE_THEN `Q:num->((num#num)#num->num)->((num#num)#num->num)->int`
     (LABEL_TAC "qprop")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `(j:num) < n` THEN ASM_SIMP_TAC[RMATRIX_RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n /\ ~(j IN J)
        ==> RESTRICTION (abc_decoder_ambient p s q)
              (\v. RESTRICTION (abc_decoder_aperture p s q a)
                     (\b.
                         (P:num->((num#num)#num->num)->((num#num)#num->num)->int)
                            j v b)) =
            frame ((g:num->num->num->int) j)`
  (LABEL_TAC "pframe") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
    MAP_EVERY EXISTS_TAC [`integer_mod_ring p`; `abc_decoder_ambient p s q`;
                          `abc_decoder_aperture p s q a`] THEN
    ASM_SIMP_TAC[RMATRIX_RESTRICTION; RESTRICTION];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_DECODER_INFLATE_CORRECT THEN
  MAP_EVERY EXISTS_TAC
   [`\j x. if x IN abc_decoder_slot s
           then
               (point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int)
                  ((g:num->num->num->int) j) x
           else poly_0 (integer_mod_ring p)`;
    `Q:num->((num#num)#num->num)->((num#num)#num->num)->int`] THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; I_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_ABC_DECODER_AMBIENT];
    ASM_REWRITE_TAC[];
    MESON_TAC[];
    MESON_TAC[ABC_DECODER_AMBIENT_VARS; FINITE_SUBSET; FINITE_ABC_DECODER_SLOT];
    ASM_SMT_TAC[ABC_DECODER_APERTURE_EMBED];
    ASM_SIMP_TAC[ABC_DECODER_TEST_PROJ_APPLY];
    ASM_SMT_TAC[RING_POLYNOMIAL_0; POLY_RING_IMP_POLYNOMIAL;
      ABC_DECODER_ORBIT_POINT_IN];
    ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[IN_RMATRIX];
    REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[ABC_DECODER_SUBST_MATRIX_POINT] THEN
      USE_THEN "qprop" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      DISCH_THEN(MP_TAC o C AP_THM `b:(num#num)#num->num` o
                 C AP_THM `v:(num#num)#num->num`) THEN
      ASM_SIMP_TAC[RESTRICTION];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    USE_THEN "resid" (MP_TAC o SPECL [`d:C`; `d':C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[abc_decoder_residual] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hin")
      (CONJUNCTS_THEN2 (LABEL_TAC "hdeg") (LABEL_TAC "hhigh"))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABC_DECODER_SUPPORT_TESTED THEN EXISTS_TAC `a:real` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN FIRST_X_ASSUM(LABEL_TAC "nz") THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
      (ISPECL [`integer_mod_ring p`; `{j | j < (n:num)}`; `abc_decoder_slot s`;
               `\j x. if x IN abc_decoder_slot s
                      then
                          (point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int)
                             ((g:num->num->num->int) j) x
                      else poly_0 (integer_mod_ring p)`;
               `\j.
                   (point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int)
                      ((g:num->num->num->int) j)`] ABC_DECODER_IN_BLOCKS_EQ)
      (rator(lhand w)))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_DECODER_JET_POLY_MUL_IN; ABC_DECODER_JET_TEST_IN];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_IN_BLOCKS_MUL o rator o
        lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC POLY_RING_IMP_POLYNOMIAL THEN
      EXISTS_TAC `{j | j < (n:num)} CROSS abc_decoder_slot s` THENL
       [ASM_SIMP_TAC[ABC_DECODER_JET_TEST_IN];
        USE_THEN "hin" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC ABC_WITT_HIGH_COEFF_EQ_ZERO THEN
    MAP_EVERY EXISTS_TAC
     [`\x:num#((num#num)#num). abc_decoder_small_wt p (SND x)`;
      `radius:real`] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ABC_WITT_HIGH_MUL_LEFT; ABC_DECODER_IN_BLOCKS_POLY;
       ABC_DECODER_SMALL_WT_NONNEG];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `(a + beta * (&4 * &s pow 2)) * &n * &q * &p pow (s - 1)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABC_DECODER_JOINT_BUDGET THEN
        EXISTS_TAC `J:num->bool` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(Q:num->((num#num)#num->num)->((num#num)#num->num)->int) j
        ((v:num->(num#num)#num->num) j) ((c:num->(num#num)#num->num) j) =
      ring_0 (integer_mod_ring p)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    REMOVE_THEN "nz" MP_TAC THEN
    ASM_SIMP_TAC[TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RING_PRODUCT_ZERO; FINITE_NUMSEG_LT;
      IN_ELIM_THM]]);;
