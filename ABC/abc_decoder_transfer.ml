(* ========================================================================= *)
(* Transfer of polarized certificates to a product of orbits (paper,         *)
(* section 6). The transfer operator T first polarizes (channels encoded by  *)
(* A), then substitutes in each channel the central vector after undoing the *)
(* mask (the center condition of the orbit). T is linear and preserves       *)
(* constants; it carries jet vanishing at the input to the per-channel       *)
(* degree and order bounds of a residual (ABC/abc_decoder_jet_decode.ml).    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_decoder_jet_decode.ml (orbits, residuals; the      *)
(*   target of T is the polynomials over integer_mod_ring p in the channel   *)
(*   variables (the j < n) CROSS abc_decoder_slot s) and of                  *)
(*   ABC/abc_polar_statement.ml (the polarization is                         *)
(*   abc_polar_polarization (the j < n) sigs A p s D d Tr, Tr universally    *)
(*   quantified). The domain of T is poly_ring (integer_mod_ring p)          *)
(*   (sigs CROSS (h < s)), as in that file.                                  *)
(* - T is a function with abc_polar_poly_linear                              *)
(*   (ABC/abc_polar_dual_pairing.ml) between the two polynomial rings; the   *)
(*   equation T 1 = 1 uses poly_1.                                           *)
(* - The jet vanishing at the input z is abc_witt_jet with the casts         *)
(*   ring_of_int (abc_witt_w p s (integer_mod_ring p)) and the zero          *)
(*   polynomial poly_0; the degree bound is abc_witt_deg with abc_witt_wt p; *)
(*   the sum over x in sigs is isum sigs.                                    *)
(* - Witt ring: prime p /\ ~(p = 2) as in ABC/abc_witt_vec.ml. The typing    *)
(*   is explicit (finite sigs, masks in the group, f a polynomial).          *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_decoder_jet_decode.ml";;
needs "ABC/abc_polar_statement.ml";;
needs "ABC/abc_witt_eval.ml";;
needs "ABC/abc_witt_weights_subst.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas. Renaming into a channel, scaled and zero weights,        *)
(* blockwise substitution after renaming (on the slots), the center of an    *)
(* orbit, linear maps at zero, integer casts in Witt vectors. The            *)
(* substitution into a subring, ABC_DECODER_TRANSFER_EXTEND_SUBRING, stands  *)
(* in ABC/abc_decoder_packet_option.ml and the image of an integer cast,     *)
(* ABC_DECODER_TRANSFER_W_MAP_INT, in ABC/abc_decoder_orbit.ml.              *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_TRANSFER_RENAME_IN = prove
 (`!(r:A ring) (j:I) (u:I->bool) (sl:X->bool) g.
        j IN u /\ g IN ring_carrier(poly_ring r sl)
        ==> tr_mv_polynomial_rename r (\y. (j,y)) g IN
            ring_carrier(poly_ring r (u CROSS sl))`,
  ASM_SMT_TAC[tr_mv_polynomial_rename; ABC_DECODER_TRANSFER_EXTEND_SUBRING;
    POLY_VAR; IN_CROSS]);;

let ABC_DECODER_TRANSFER_DEG_ZERO_WT = prove
 (`!(r:A ring) (f:(V->num)->A). abc_witt_deg r (\y. &0) (&0) f`,
  REWRITE_TAC[abc_witt_deg; abc_witt_on_supp; abc_witt_weight; REAL_MUL_RZERO;
    SUM_0; REAL_LE_REFL]);;

let ABC_DECODER_TRANSFER_DEG_SCALE = prove
 (`!(r:A ring) (w:V->real) c d f.
        &0 <= c /\ abc_witt_deg r w d f
        ==> abc_witt_deg r (\x. c * w x) (c * d) f`,
  REWRITE_TAC[abc_witt_deg; abc_witt_on_supp; abc_witt_weight] THEN
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `x * c * y:real = c * (x * y)`] THEN
  ASM_SMT_TAC[SUM_LMUL; REAL_LE_LMUL]);;

let ABC_DECODER_TRANSFER_IN_BLOCKS_RENAME_SLOT = prove
 (`!(r:A ring) (f:I->X->(X->num)->A) i (sl:X->bool) g.
        (!x. x IN sl ==> ring_polynomial r (f i x)) /\
        g IN ring_carrier(poly_ring r sl)
        ==> abc_decoder_in_blocks r f (tr_mv_polynomial_rename r (\y. (i,y))
            g) =
            tr_mv_polynomial_rename r (\y. (i,y))
              (poly_extend (r,poly_ring r (:X)) (poly_const r) (f i) g)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `abc_decoder_in_blocks r
      (\j x. if x IN sl then (f:I->X->(X->num)->A) j x else poly_0 r)
      (tr_mv_polynomial_rename r (\y. (i:I,y)) g)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_IN_BLOCKS_EQ THEN
    MAP_EVERY EXISTS_TAC [`{i:I}`; `sl:X->bool`] THEN
    ASM_SMT_TAC[ABC_DECODER_TRANSFER_RENAME_IN];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_IN_BLOCKS_RENAME o
    lhand o snd) THEN
  ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; RING_POLYNOMIAL_0; POLY_EXTEND_EQ;
    ABC_DECODER_INFLATE_IN_POLY_UNIV]);;

let ABC_DECODER_TRANSFER_CENTER = prove
 (`!p s point.
        abc_decoder_orbit p s point
        ==> ?th. !g. g IN group_carrier(abc_decoder_g s integer_ring)
                 ==> th g IN
                     ring_carrier(abc_witt_w p s
                       (poly_ring (integer_mod_ring p) (abc_decoder_slot s))) /\
                     abc_witt_w_deg p s (integer_mod_ring p)
                       (abc_decoder_carnot p) (&s) (th g) /\
                     !y. poly_extend (integer_mod_ring p,
                           poly_ring (integer_mod_ring p) (:(num#num)#num))
                           (poly_const (integer_mod_ring p))
                           (point (group_mul(abc_decoder_g s integer_ring) g
                                     (abc_decoder_central integer_ring s y))) o
                         th g =
                         ring_add (abc_witt_w p s (poly_ring (integer_mod_ring
                             p)
                                                     (:(num#num)#num)))
                           (ring_of_int (abc_witt_w p s
                              (poly_ring (integer_mod_ring p)
                                         (:(num#num)#num))) y)
                           (abc_decoder_center_var p s)`,
  ASM_SMT_TAC[abc_decoder_orbit]);;

let ABC_DECODER_TRANSFER_POLY_0_IN = prove
 (`!(r:A ring) (S:V->bool). poly_0 r IN ring_carrier(poly_ring r S)`,
  MESON_TAC[RING_0; POLY_RING_CLAUSES]);;

let ABC_DECODER_TRANSFER_POLY_SUB_0 = prove
 (`!(r:A ring) (f:(V->num)->A).
        ring_polynomial r f ==> poly_sub r f (poly_0 r) = f`,
  ASM_SMT_TAC[ring_polynomial; ring_powerseries; poly_sub; POLY_0; FUN_EQ_THM;
    RING_SUB_RZERO]);;

let ABC_DECODER_TRANSFER_SUM_INT = prove
 (`!(R:B ring) (sg:X->bool) (a:X->int) (b:X->int).
        FINITE sg
        ==> ring_sum R sg (\j. ring_mul R (ring_of_int R (a j))
                                          (ring_of_int R (b j))) =
            ring_of_int R (isum sg (\x. a x * b x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INTEGER_RING_SUM] THEN
  MP_TAC(ISPEC `R:B ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  DISCH_THEN(MP_TAC o ISPECL [`\x:X. (a:X->int) x * b x`; `sg:X->bool`] o
    MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; o_DEF; RING_OF_INT_MUL]);;

let ABC_DECODER_TRANSFER_W_MAP_ADD_INT = prove
 (`!p s (r1:A ring) (r2:B ring) g k a.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r1,r2) g /\
        a IN ring_carrier(abc_witt_w p s r1)
        ==> g o ring_add (abc_witt_w p s r1)
                  (ring_of_int (abc_witt_w p s r1) k) a =
            ring_add (abc_witt_w p s r2)
              (ring_of_int (abc_witt_w p s r2) k) (g o a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r1:A ring`; `r2:B ring`; `g:A->B`]
    ABC_WITT_W_MAP) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_OF_INT;
    RING_HOMOMORPHISM_RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The transfer operator: T f is abc_witt_waeval of Tr f at the channel      *)
(* renamings of the center vectors.                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_EXISTS_TRANSFER = prove
 (`!p s n point q (sigs:X->bool) (mask:num->num->num->int) (A:num->X->int)
    D Tr.
        prime p /\ ~(p = 2) /\ abc_decoder_orbit p s point /\ FINITE sigs /\
        (!j. j < n ==> mask j IN group_carrier(abc_decoder_g s integer_ring)) /\
        abc_polar_polarization {j | j < n} sigs A p s D
          (&s * &q * &p pow (s - 1)) Tr
        ==> ?T. abc_polar_poly_linear (integer_mod_ring p)
                  (sigs CROSS {h | h < s})
                  ({j | j < n} CROSS abc_decoder_slot s) T /\
                T (poly_1 (integer_mod_ring p)) = poly_1 (integer_mod_ring p) /\
                !(z:X->int) r f.
                  f IN ring_carrier(poly_ring (integer_mod_ring p)
                                              (sigs CROSS {h | h < s})) /\
                  abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) D f /\
                  abc_witt_jet p s (integer_mod_ring p)
                    (\i. ring_of_int (abc_witt_w p s (integer_mod_ring p))
                                     (z i))
                    r f (poly_0 (integer_mod_ring p))
                  ==> abc_decoder_residual p s n point q
                        (\i. group_mul(abc_decoder_g s integer_ring) (mask i)
                               (abc_decoder_central integer_ring s
                                  (isum sigs (\x. A i x * z x))))
                        r (T f)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_DECODER_ORBIT_IMP) THEN
  FIRST_ASSUM(X_CHOOSE_THEN
    `th:(num->num->int)->num->((num#num)#num->num)->int` (LABEL_TAC "cen") o
    MATCH_MP ABC_DECODER_TRANSFER_CENTER) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [abc_polar_polarization]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tlin") (CONJUNCTS_THEN2
    (LABEL_TAC "t1") (CONJUNCTS_THEN2 (LABEL_TAC "tdeg") (LABEL_TAC
        "tjet"))))) THEN
  (ABBREV_TAC
   `xc = \(j:num) (h:num).
            if j < n
            then tr_mv_polynomial_rename (integer_mod_ring p) (\y. (j,y))
                   ((th:(num->num->int)->num->((num#num)#num->num)->int)
                      ((mask:num->num->num->int) j) h)
            else poly_0 (integer_mod_ring p)` THEN
  SUBGOAL_THEN
   `!j h. (xc:num->num->(num#((num#num)#num)->num)->int) j h IN
          ring_carrier(poly_ring (integer_mod_ring p)
                         ({j:num | j < n} CROSS abc_decoder_slot s))`
  (LABEL_TAC "xcin") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "xc" THEN
    COND_CASES_TAC THEN REWRITE_TAC[ABC_DECODER_TRANSFER_POLY_0_IN] THEN
    MATCH_MP_TAC ABC_DECODER_TRANSFER_RENAME_IN THEN
        ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j h. (xc:num->num->(num#((num#num)#num)->num)->int) j h IN
          ring_carrier(poly_ring (integer_mod_ring p) (:num#((num#num)#num)))`
  (LABEL_TAC "xcu") THENL
   [ASM_SMT_TAC[ABC_DECODER_INFLATE_IN_POLY_UNIV; POLY_RING_IMP_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring (integer_mod_ring p) (:num#num),
      poly_ring (integer_mod_ring p) (:num#((num#num)#num)))
     (abc_witt_waeval (integer_mod_ring p,
                       poly_ring (integer_mod_ring p) (:num#((num#num)#num)))
        (poly_const (integer_mod_ring p))
        (xc:num->num->(num#((num#num)#num)->num)->int))`
  (LABEL_TAC "whom") THENL
   [MATCH_MP_TAC ABC_WITT_RING_HOMOMORPHISM_WAEVAL THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC]) THEN
  (USE_THEN "tlin" (STRIP_ASSUME_TAC o REWRITE_RULE[abc_polar_poly_linear]) THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier(poly_ring (integer_mod_ring p)
                            ((sigs:X->bool) CROSS {h:num | h < s}))
        ==> abc_witt_waeval (integer_mod_ring p,
                             poly_ring (integer_mod_ring p)
                                       (:num#((num#num)#num)))
              (poly_const (integer_mod_ring p))
              (xc:num->num->(num#((num#num)#num)->num)->int)
              ((Tr:((X#num->num)->int)->((num#num->num)->int)) f) IN
            ring_carrier(poly_ring (integer_mod_ring p)
                           ({j:num | j < n} CROSS abc_decoder_slot s))`
  (LABEL_TAC "tin") THENL
   [ASM_SMT_TAC[abc_witt_waeval; ABC_DECODER_TRANSFER_EXTEND_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier(poly_ring (integer_mod_ring p)
                            ((sigs:X->bool) CROSS {h:num | h < s}))
        ==> (Tr:((X#num->num)->int)->((num#num->num)->int)) f IN
            ring_carrier(poly_ring (integer_mod_ring p) (:num#num))`
  (LABEL_TAC "tru") THENL
   [ASM_SMT_TAC[ABC_DECODER_INFLATE_IN_POLY_UNIV; POLY_RING_IMP_POLYNOMIAL];
    ALL_TAC] THEN
  EXISTS_TAC
   `\f. abc_witt_waeval (integer_mod_ring p,
                         poly_ring (integer_mod_ring p) (:num#((num#num)#num)))
          (poly_const (integer_mod_ring p))
          (xc:num->num->(num#((num#num)#num)->num)->int)
          ((Tr:((X#num->num)->int)->((num#num->num)->int)) f)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC) THENL
  [(REWRITE_TAC[abc_polar_poly_linear] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "whom" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(Tr:((X#num->num)->int)->((num#num->num)->int)) x`;
      `(Tr:((X#num->num)->int)->((num#num->num)->int)) y`]) THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "whom" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`poly_const (integer_mod_ring p) c:(num#num->num)->int`;
      `(Tr:((X#num->num)->int)->((num#num->num)->int)) x`]) THEN
    ASM_SMT_TAC[POLY_CONST; POLY_RING_CLAUSES; ABC_WITT_WAEVAL_C;
      RING_HOMOMORPHISM_POLY_CONST]]);
   (ASM_REWRITE_TAC[] THEN
  USE_THEN "whom" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  REWRITE_TAC[POLY_RING_CLAUSES]);
   (MAP_EVERY X_GEN_TAC [`z:X->int`; `rad:real`; `f:(X#num->num)->int`] THEN
  STRIP_TAC THEN REWRITE_TAC[abc_decoder_residual] THEN
  CONJ_TAC THENL [USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
  CONJ_TAC) THENL
    [(X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&s pow 2 * &q * &p pow (s - 1) = &s * (&s * &q * &p pow (s - 1))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[abc_witt_waeval] THEN
  SUBGOAL_THEN
   `poly_const (integer_mod_ring p):int->(num#((num#num)#num)->num)->int =
    poly_const (integer_mod_ring p) o I`
  SUBST1_TAC THENL [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_DEG_AEVAL THEN
  EXISTS_TAC `\x:num#num. &s * (if FST x = i then abc_witt_wt p x else &0)` THEN
  REWRITE_TAC[RING_HOMOMORPHISM_I] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GSYM ABC_DECODER_INFLATE_IN_POLY_UNIV];
    MATCH_MP_TAC ABC_DECODER_TRANSFER_DEG_SCALE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `h:num`] THEN
  EXPAND_TAC "xc" THEN
  ASM_CASES_TAC `(j:num) < n` THEN ASM_REWRITE_TAC[ABC_WITT_DEG_ZERO] THEN
  SUBGOAL_THEN
   `(th:(num->num->int)->num->((num#num)#num->num)->int)
      ((mask:num->num->num->int) j) IN
    ring_carrier(abc_witt_w p s
      (poly_ring (integer_mod_ring p) (abc_decoder_slot s))) /\
    abc_witt_w_deg p s (integer_mod_ring p) (abc_decoder_carnot p) (&s)
      (th (mask j))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_DEG_RENAME THEN
  ASM_CASES_TAC `j:num = i` THENL
   [ASM_SMT_TAC[abc_decoder_channel_wt; POLY_RING_IMP_POLYNOMIAL;
      abc_witt_w_deg; abc_witt_wt; ABC_WITT_W_SLOT_GE; POLY_RING_CLAUSES;
      ABC_WITT_DEG_ZERO; ABC_WITT_W_SLOT_IN_CARRIER];
    EXISTS_TAC `\y:(num#num)#num. &0` THEN
    ASM_SIMP_TAC[abc_decoder_channel_wt; REAL_LE_REFL; REAL_MUL_RZERO;
      ABC_DECODER_TRANSFER_DEG_ZERO_WT] THEN
    ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; ABC_WITT_W_SLOT_IN_CARRIER]]);
     (SUBGOAL_THEN
   `abc_witt_high (integer_mod_ring p) (abc_witt_wt p) rad
      (abc_witt_shift p s (integer_mod_ring p)
         (\i. ring_of_int (abc_witt_w p s (integer_mod_ring p))
                (isum (sigs:X->bool) (\x. (A:num->X->int) i x * z x)))
         ((Tr:((X#num->num)->int)->((num#num->num)->int)) f))`
  (LABEL_TAC "hj") THENL
   [USE_THEN "tjet" (MP_TAC o SPECL
     [`f:(X#num->num)->int`; `poly_0 (integer_mod_ring p):(X#num->num)->int`;
      `\i. ring_of_int (abc_witt_w p s (integer_mod_ring p)) ((z:X->int) i)`;
      `rad:real`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ABC_DECODER_TRANSFER_POLY_0_IN; ABC_WITT_DEG_ZERO;
         RING_OF_INT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_DECODER_TRANSFER_SUM_INT] THEN
    ASM_SMT_TAC[ABC_POLAR_POLY_LINEAR_0; abc_witt_jet;
      ABC_DECODER_TRANSFER_POLY_SUB_0; ABC_DECODER_INFLATE_IN_POLY_UNIV];
    ALL_TAC]) THEN
     (SUBGOAL_THEN
   `abc_decoder_in_blocks (integer_mod_ring p)
      (\j. point (group_mul (abc_decoder_g s integer_ring)
                   ((mask:num->num->num->int) j)
                   (abc_decoder_central integer_ring s
                      (isum (sigs:X->bool) (\x. (A:num->X->int) j x * z x)))))
      (abc_witt_waeval (integer_mod_ring p,
                        poly_ring (integer_mod_ring p) (:num#((num#num)#num)))
         (poly_const (integer_mod_ring p))
         (xc:num->num->(num#((num#num)#num)->num)->int)
         ((Tr:((X#num->num)->int)->((num#num->num)->int)) f)) =
    abc_witt_waeval (integer_mod_ring p,
                     poly_ring (integer_mod_ring p) (:num#((num#num)#num)))
      (poly_const (integer_mod_ring p))
      (\i. tr_mv_polynomial_rename (integer_mod_ring p) (\y. (i,y)) o
           abc_decoder_center_var p s)
      (abc_witt_shift p s (integer_mod_ring p)
         (\i. ring_of_int (abc_witt_w p s (integer_mod_ring p))
                (isum sigs (\x. A i x * z x)))
         (Tr f))`
  SUBST1_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[abc_witt_waeval] THEN
    SUBGOAL_THEN
     `poly_const (integer_mod_ring p):int->(num#((num#num)#num)->num)->int =
      poly_const (integer_mod_ring p) o I`
    SUBST1_TAC THENL [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
    MATCH_MP_TAC ABC_WITT_HIGH_AEVAL THEN
    EXISTS_TAC `abc_witt_wt p:num#num->real` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[o_THM; tr_mv_polynomial_rename; POLY_EXTEND];
      MATCH_MP_TAC POLY_RING_IMP_POLYNOMIAL THEN
      EXISTS_TAC `{v:num#num | SND v < s}` THEN
      REWRITE_TAC[GSYM abc_witt_wp] THEN MATCH_MP_TAC ABC_WITT_SHIFT_WP THEN
      ASM_REWRITE_TAC[RING_OF_INT; abc_witt_wp] THEN
      MATCH_MP_TAC POLY_RING_MONO THEN
      EXISTS_TAC `{j:num | j < n} CROSS {h:num | h < s}` THEN
      ASM_SMT_TAC[IN_CROSS];
      REWRITE_TAC[FORALL_PAIR_THM; o_THM] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `h:num`] THEN
      REWRITE_TAC[abc_decoder_center_var; abc_witt_w_mk] THEN
      COND_CASES_TAC THENL
       [ASM_SMT_TAC[TR_MV_POLYNOMIAL_RENAME_VAR; ABC_WITT_LOW_X;
         abc_decoder_slot_central; abc_decoder_small_wt; abc_witt_wt];
        MP_TAC(ISPECL [`integer_mod_ring p`; `\y:(num#num)#num. (i:num,y)`;
                       `(:(num#num)#num)`]
          TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM) THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_0; POLY_RING_CLAUSES;
          ABC_WITT_LOW_ZERO]]]]) THEN
     (TRANS_TAC EQ_TRANS
   `abc_decoder_in_blocks (integer_mod_ring p)
      (\j u. if u IN abc_decoder_slot s
             then point (group_mul (abc_decoder_g s integer_ring)
                          ((mask:num->num->num->int) j)
                          (abc_decoder_central integer_ring s
                             (isum (sigs:X->bool)
                                (\x. (A:num->X->int) j x * z x)))) u
             else poly_0 (integer_mod_ring p))
      (abc_witt_waeval (integer_mod_ring p,
                        poly_ring (integer_mod_ring p) (:num#((num#num)#num)))
         (poly_const (integer_mod_ring p))
         (xc:num->num->(num#((num#num)#num)->num)->int)
         ((Tr:((X#num->num)->int)->((num#num->num)->int)) f))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_IN_BLOCKS_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`;
    `poly_ring (integer_mod_ring p) (:num#((num#num)#num))`;
    `poly_ring (integer_mod_ring p) (:num#((num#num)#num))`;
    `poly_const (integer_mod_ring p):int->(num#((num#num)#num)->num)->int`;
    `abc_decoder_in_blocks (integer_mod_ring p)
      (\j u. if u IN abc_decoder_slot s
             then point (group_mul (abc_decoder_g s integer_ring)
                          ((mask:num->num->num->int) j)
                          (abc_decoder_central integer_ring s
                             (isum (sigs:X->bool)
                                (\x. (A:num->X->int) j x * z x)))) u
             else poly_0 (integer_mod_ring p))`;
    `xc:num->num->(num#((num#num)#num)->num)->int`;
    `(Tr:((X#num->num)->int)->((num#num->num)->int)) f`]
    ABC_WITT_ALG_HOM_WAEVAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_DECODER_IN_BLOCKS_HOM;
     ABC_DECODER_INFLATE_IN_POLY_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_WITT_WAEVAL_SHIFT o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_OF_INT] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ABC_WITT_W_MAP_IN_CARRIER;
        TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM; abc_decoder_center_var;
        ABC_WITT_W_MK; POLY_VAR_UNIV];
      REWRITE_TAC[abc_witt_wp] THEN MATCH_MP_TAC
          POLY_RING_MONO THEN
      EXISTS_TAC `{j:num | j < n} CROSS {h:num | h < s}` THEN
      ASM_SMT_TAC[IN_CROSS]];
    DISCH_THEN SUBST1_TAC]) THEN
     (REWRITE_TAC[abc_witt_waeval] THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `{j:num | j < n} CROSS {h:num | h < s}` THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; o_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ABC_DECODER_IN_BLOCKS_ALT; POLY_EXTEND];
    ASM_SIMP_TAC[ABC_DECODER_IN_BLOCKS_ALT; POLY_EXTEND_CONST;
      RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `h:num`] THEN STRIP_TAC THEN
  EXPAND_TAC "xc" THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul (abc_decoder_g s integer_ring) ((mask:num->num->num->int) j)
      (abc_decoder_central integer_ring s
         (isum (sigs:X->bool) (\x. (A:num->X->int) j x * z x))) IN
    group_carrier(abc_decoder_g s integer_ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; ABC_DECODER_CENTRAL_IN; INTEGER_RING];
    ALL_TAC] THEN
  USE_THEN "cen" (MP_TAC o SPEC `(mask:num->num->num->int) j`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (LABEL_TAC "cj"))) THEN
  SUBGOAL_THEN
   `(th:(num->num->int)->num->((num#num)#num->num)->int)
      ((mask:num->num->num->int) j) h IN
    ring_carrier(poly_ring (integer_mod_ring p) (abc_decoder_slot s))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (ISPECL [`integer_mod_ring p`;
      `\j u. if u IN abc_decoder_slot s
             then (point:(num->num->int)->(num#num)#num->
                         ((num#num)#num->num)->int)
                        (group_mul (abc_decoder_g s integer_ring)
                          ((mask:num->num->num->int) j)
                          (abc_decoder_central integer_ring s
                             (isum (sigs:X->bool)
                                (\x. (A:num->X->int) j x * z x)))) u
             else poly_0 (integer_mod_ring p)`;
      `j:num`; `abc_decoder_slot s`]
          ABC_DECODER_TRANSFER_IN_BLOCKS_RENAME_SLOT) o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:(num#num)#num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POLY_RING_IMP_POLYNOMIAL THEN
    ASM_SMT_TAC[ABC_DECODER_ORBIT_POINT_IN];
    DISCH_THEN SUBST1_TAC]) THEN
     (MP_TAC(ISPECL [`p:num`; `s:num`; `integer_mod_ring p`;
    `poly_ring (integer_mod_ring p) (:num#((num#num)#num))`;
    `poly_const (integer_mod_ring p):int->(num#((num#num)#num)->num)->int`;
    `isum (sigs:X->bool) (\x. (A:num->X->int) j x * z x)`]
        ABC_DECODER_TRANSFER_W_MAP_INT) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`;
    `poly_ring (integer_mod_ring p) (:(num#num)#num)`;
    `poly_ring (integer_mod_ring p) (:num#((num#num)#num))`;
    `tr_mv_polynomial_rename (integer_mod_ring p) (\y:(num#num)#num.
        (j:num,y))`;
    `isum (sigs:X->bool) (\x. (A:num->X->int) j x * z x)`;
    `abc_decoder_center_var p s`] ABC_DECODER_TRANSFER_W_MAP_ADD_INT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM; abc_decoder_center_var;
     ABC_WITT_W_MK; POLY_VAR_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "cj" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `abc_decoder_slot s` THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `u:(num#num)#num` THEN DISCH_TAC THEN
  REWRITE_TAC[ABC_DECODER_INFLATE_IN_POLY_UNIV] THEN
  MATCH_MP_TAC POLY_RING_IMP_POLYNOMIAL THEN
  EXISTS_TAC `abc_decoder_slot s` THEN
  MATCH_MP_TAC ABC_DECODER_ORBIT_POINT_IN THEN ASM_REWRITE_TAC[])]]);;
