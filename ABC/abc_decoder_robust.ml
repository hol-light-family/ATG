(* ========================================================================= *)
(* Robust decoding (paper, section 6): apply the transfer operator to each   *)
(* entry of the certificate; it is linear and preserves constants, so probe  *)
(* differences and the comparison with the identity satisfy the residual     *)
(* conditions, and ABC_DECODER_READ_JETS gives the decoder identities. Hence *)
(* the packet of every frame of an orbit decodes robustly                    *)
(* (ABC_DECODER_FRAME_DATA_ROBUST), and the decoder specification follows    *)
(* from the orbits of ABC_DECODER_ORBIT_STATEMENT and the frames of          *)
(* ABC_DECODER_FRAME_REALIZE (ABC_DECODER_DECODER).                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_decoder_spec.ml (robust packets with universe sets *)
(*   of type variables), ABC/abc_decoder_transfer.ml and                     *)
(*   ABC/abc_decoder_packet_frame.ml (the packet of a frame is               *)
(*   abc_decoder_frame_data_packet p s q a frame).                           *)
(* - Witt ring: ABC_DECODER_FRAME_DATA_ROBUST assumes prime p /\ ~(p = 2)    *)
(*   (ABC/abc_witt_vec.ml); the orbits of ABC_DECODER_ORBIT_STATEMENT are    *)
(*   those of the odd primes, and the robust part of ABC_DECODER_DECODER     *)
(*   concerns odd primes (see ABC/abc_decoder_spec.ml); at p = 2 the proof   *)
(*   takes a trivial strong packet (ABC_DECODER_ROBUST_TRIVIAL_STRONG).      *)
(* - ABC_DECODER_DECODER states the decoder specification itself (no         *)
(*   constant names it), for all universe sets sigu, labu, altu, rowu, colu  *)
(*   of its type variables. The orbit statement and the packet realization   *)
(*   are not hypotheses of it: they are the theorems                         *)
(*   ABC_DECODER_ORBIT_STATEMENT of ABC/abc_decoder_orbit_proof.ml and       *)
(*   ABC_DECODER_FRAME_REALIZE of ABC/abc_decoder_packet_realize.ml, cited   *)
(*   in the proof; this file therefore also needs these two files.           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 37 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_decoder_spec.ml";;
needs "ABC/abc_decoder_transfer.ml";;
needs "ABC/abc_decoder_packet_realize.ml";;
needs "ABC/abc_decoder_orbit_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas. Transport of the decoder identities from the ambient and          *)
(* aperture monomials to the coded packet sets, linear maps on polynomial    *)
(* matrices, reduction of integer probe entries modulo p.                    *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ROBUST_TUPLE_IN = prove
 (`!(u:I->bool) (vr:K->bool) (c:K->J) y.
        y IN cartesian_product u (\j. vr)
        ==> RESTRICTION u (\j. c (y j)) IN cartesian_product u (\j. IMAGE c
            vr)`,
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION; FUN_IN_IMAGE]);;

let ABC_DECODER_ROBUST_TUPLE_INV_IN = prove
 (`!(u:I->bool) (vr:K->bool) (c:K->J) (d:J->K) x.
        (!v. v IN vr ==> d (c v) = v) /\
        x IN cartesian_product u (\j. IMAGE c vr)
        ==> RESTRICTION u (\j. d (x j)) IN cartesian_product u (\j. vr)`,
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION; IN_IMAGE]);;

let ABC_DECODER_ROBUST_TUPLE_INV_L = prove
 (`!(u:I->bool) (vr:K->bool) (c:K->J) (d:J->K) y.
        (!v. v IN vr ==> d (c v) = v) /\ y IN cartesian_product u (\j. vr)
        ==> RESTRICTION u (\j. d (RESTRICTION u (\j. c (y j)) j)) = y`,
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_UNIQUE_ALT]);;

let ABC_DECODER_ROBUST_TUPLE_INV_R = prove
 (`!(u:I->bool) (vr:K->bool) (c:K->J) (d:J->K) x.
        (!v. v IN vr ==> d (c v) = v) /\
        x IN cartesian_product u (\j. IMAGE c vr)
        ==> RESTRICTION u (\j. c (RESTRICTION u (\j. d (x j)) j)) = x`,
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_UNIQUE_ALT; RESTRICTION; IN_IMAGE]);;

let ABC_DECODER_ROBUST_TUPLE_SUM = prove
 (`!(r:A ring) (u:I->bool) (vr:K->bool) (c:K->J) (d:J->K) (rws:R->bool) f.
        (!v. v IN vr ==> d (c v) = v)
        ==> ring_sum r (cartesian_product u (\j. IMAGE c vr) CROSS rws) f =
            ring_sum r (cartesian_product u (\j. vr) CROSS rws)
              (\y. f (RESTRICTION u (\j. c (FST y j)), SND y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cartesian_product u (\j. IMAGE (c:K->J) vr) CROSS (rws:R->bool) =
    IMAGE (\y. RESTRICTION (u:I->bool) (\j. c (FST y j)),SND y)
          (cartesian_product u (\j. vr) CROSS rws)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; EXISTS_PAIR_THM;
                IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:I->J`; `e:R`] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`RESTRICTION (u:I->bool) (\j. (d:J->K) ((x:I->J)
          j))`; `e:R`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_DECODER_ROBUST_TUPLE_INV_R THEN
        EXISTS_TAC `vr:K->bool` THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[ABC_DECODER_ROBUST_TUPLE_INV_IN]];
      STRIP_TAC THEN ASM_SIMP_TAC[ABC_DECODER_ROBUST_TUPLE_IN]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`y1:I->K`; `e1:R`; `y2:I->K`; `e2:R`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`u:I->bool`; `vr:K->bool`; `c:K->J`; `d:J->K`;
                   `y1:I->K`] ABC_DECODER_ROBUST_TUPLE_INV_L) THEN
    MP_TAC(ISPECL [`u:I->bool`; `vr:K->bool`; `c:K->J`; `d:J->K`;
                   `y2:I->K`] ABC_DECODER_ROBUST_TUPLE_INV_L) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let ABC_DECODER_ROBUST_TRANSPORT = prove
 (`!(r:A ring) n (vr:K->bool) (br:K->bool) (c:K->J) (d:J->K) (rws:R->bool)
    (cls:C->bool) (decr:(num->K)#C->(num->K)#R->A) (P:num->J->J->A)
    (Sm:R->C->A) (Y:C->C->A) (prj:K->K->A).
     (!v. v IN vr ==> d (c v) = v) /\ (!b. b IN br ==> d (c b) = b) /\
     (!d1 d2. d1 IN cls /\ d2 IN cls ==> Y d1 d2 IN ring_carrier r) /\
     rmatrix_mul r (cartesian_product {j:num | j < n} (\j. br) CROSS cls)
                   (cartesian_product {j:num | j < n} (\j. vr) CROSS rws)
                   (cartesian_product {j:num | j < n} (\j. br) CROSS cls)
        decr
        (tr_matrix_kronecker r (cartesian_product {j:num | j < n} (\j. vr))
            (cartesian_product {j:num | j < n} (\j. br)) rws cls
            (tr_matrix_approx_pi_kronecker r {j:num | j < n} (\j. vr) (\j. br)
               (\j v b. P j (c v) (c b)))
            Sm) =
     tr_matrix_kronecker r (cartesian_product {j:num | j < n} (\j. br))
         (cartesian_product {j:num | j < n} (\j. br)) cls cls
         (tr_matrix_approx_pi_kronecker r {j:num | j < n} (\j. br) (\j. br)
            (\j. rmatrix_mul r br vr br prj (\v b. P j (c v) (c b))))
         Y
     ==> rmatrix_mul r
           (cartesian_product {j:num | j < n} (\j. IMAGE c br) CROSS cls)
           (cartesian_product {j:num | j < n} (\j. IMAGE c vr) CROSS rws)
           (cartesian_product {j:num | j < n} (\j. IMAGE c br) CROSS cls)
           (RESTRICTION
              (cartesian_product {j:num | j < n} (\j. IMAGE c br) CROSS cls)
              (\x. RESTRICTION
                 (cartesian_product {j:num | j < n} (\j. IMAGE c vr) CROSS rws)
                 (\y. decr (RESTRICTION {j:num | j < n} (\j. d (FST x j)),SND x)
                           (RESTRICTION {j:num | j < n} (\j. d (FST y j)),SND
                               y))))
           (tr_matrix_kronecker r
              (cartesian_product {j:num | j < n} (\j. IMAGE c vr))
              (cartesian_product {j:num | j < n} (\j. IMAGE c br)) rws cls
              (tr_matrix_approx_pi_kronecker r {j:num | j < n}
                 (\j. IMAGE c vr) (\j. IMAGE c br) P)
              Sm) =
         tr_matrix_kronecker r
           (cartesian_product {j:num | j < n} (\j. IMAGE c br))
           (cartesian_product {j:num | j < n} (\j. IMAGE c br)) cls cls
           (tr_matrix_approx_pi_kronecker r {j:num | j < n}
              (\j. IMAGE c br) (\j. IMAGE c br)
              (\j. rmatrix_mul r (IMAGE c br) (IMAGE c vr) (IMAGE c br)
                     (RESTRICTION (IMAGE c br)
                        (\x. RESTRICTION (IMAGE c vr) (\y. prj (d x) (d y))))
                     (P j)))
           Y`,
  (REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "raw")))) THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `cartesian_product {j:num | j < n} (\j. IMAGE (c:K->J) br) CROSS
     (cls:C->bool)`;
    `cartesian_product {j:num | j < n} (\j. IMAGE (c:K->J) br) CROSS
     (cls:C->bool)`] THEN
  REWRITE_TAC[RMATRIX_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_MATRIX_KRONECKER_IN_RMATRIX THEN
    ASM_SIMP_TAC[TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RING_PRODUCT];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`xb:num->J`; `e1:C`; `xb':num->J`; `e2:C`] THEN
  STRIP_TAC) THEN
  (SUBGOAL_THEN
   `?b0 b0'. b0 IN cartesian_product {j:num | j < n} (\j. br:K->bool) /\
             b0' IN cartesian_product {j:num | j < n} (\j. br) /\
             xb = RESTRICTION {j:num | j < n} (\j. (c:K->J) (b0 j)) /\
             xb' = RESTRICTION {j:num | j < n} (\j. c (b0' j))`
  (X_CHOOSE_THEN `b0:num->K` (X_CHOOSE_THEN `b0':num->K`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN SUBST_ALL_TAC))))) THENL
   [MAP_EVERY EXISTS_TAC
     [`RESTRICTION {j:num | j < n} (\j. (d:J->K) (xb j))`;
      `RESTRICTION {j:num | j < n} (\j. (d:J->K) (xb' j))`] THEN
    REPEAT CONJ_TAC THEN
    ((MATCH_MP_TAC ABC_DECODER_ROBUST_TUPLE_INV_IN THEN
      EXISTS_TAC `c:K->J`) ORELSE
     (CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_DECODER_ROBUST_TUPLE_INV_R THEN
      EXISTS_TAC `br:K->bool`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_CROSS; TR_MATRIX_KRONECKER_COMPONENT;
               TR_MATRIX_APPROX_PI_KRONECKER_APPLY] THEN
  USE_THEN "raw" (MP_TAC o C AP_THM `(b0':num->K,e2:C)` o
    C AP_THM `(b0:num->K,e1:C)`) THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_CROSS;
               TR_MATRIX_KRONECKER_COMPONENT;
               TR_MATRIX_APPROX_PI_KRONECKER_APPLY] THEN
  MATCH_MP_TAC(MESON[] `(a:A) = a' /\ (b:A) = b' ==> a' = b' ==> a = b`) THEN
  CONJ_TAC) THENL
  [(MP_TAC(ISPECL [`r:A ring`; `{j:num | j < n}`; `vr:K->bool`; `c:K->J`;
                 `d:J->K`; `rws:R->bool`] ABC_DECODER_ROBUST_TUPLE_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`y0:num->K`; `e:R`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; IN_CROSS; ABC_DECODER_ROBUST_TUPLE_IN] THEN
  MP_TAC(ISPECL [`{j:num | j < n}`; `br:K->bool`; `c:K->J`; `d:J->K`;
                 `b0:num->K`] ABC_DECODER_ROBUST_TUPLE_INV_L) THEN
  MP_TAC(ISPECL [`{j:num | j < n}`; `vr:K->bool`; `c:K->J`; `d:J->K`;
                 `y0:num->K`] ABC_DECODER_ROBUST_TUPLE_INV_L) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ROBUST_TUPLE_IN; TR_MATRIX_KRONECKER_COMPONENT;
               TR_MATRIX_APPROX_PI_KRONECKER_APPLY] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[RESTRICTION]);
   (AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; IN_ELIM_THM] THEN
  SUBGOAL_THEN `(b0:num->K) i IN br /\ (b0':num->K) i IN br`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; FUN_IN_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM; RESTRICTION_DEFINED; FUN_IN_IMAGE])]);;

let ABC_DECODER_ROBUST_CROSS_EQ = prove
 (`!(vs:X->bool) s. {v:X#num | FST v IN vs /\ SND v < s} =
                    vs CROSS {h:num | h < s}`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM]);;

let ABC_DECODER_ROBUST_MUL_REM = prove
 (`!x a n:int. (x * a rem n) rem n = (x * a) rem n`,
  ASM_SMT_TAC[INT_MUL_REM; INT_REM_REM]);;

let ABC_DECODER_ROBUST_POLY_MUL_CONST_REM = prove
 (`!p (f:(V->num)->int) a.
        poly_mul (integer_mod_ring p) f (poly_const (integer_mod_ring p) a) =
        poly_mul (integer_mod_ring p) f
          (poly_const (integer_mod_ring p) (a rem &p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly_mul; FUN_EQ_THM] THEN GEN_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[poly_const] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING; ABC_DECODER_ROBUST_MUL_REM]);;

let ABC_DECODER_ROBUST_SUM_SUB = prove
 (`!(k:A ring) (S:V->bool) S' (t:K->bool) f.
        FINITE t /\ S SUBSET S' /\
        (!i. i IN t ==> f i IN ring_carrier(poly_ring k S))
        ==> ring_sum (poly_ring k S) t f = ring_sum (poly_ring k S') t f`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; POLY_RING_CLAUSES; POLY_RING_MONO]);;

let ABC_DECODER_ROBUST_SUB_AS_ADD = prove
 (`!(k:A ring) (x:(V->num)->A) y.
        ring_polynomial k y
        ==> poly_sub k x y =
            poly_add k x
              (poly_mul k (poly_const k (ring_neg k (ring_1 k))) y)`,
  ASM_SMT_TAC[POLY_MUL_CONST; RING_NEG; RING_1; poly_sub; poly_add; FUN_EQ_THM; ring_sub;
    ring_polynomial; ring_powerseries; RING_MUL_LNEG; RING_MUL_LID]);;

let ABC_DECODER_ROBUST_POLY_MUL_IN = prove
 (`!(k:A ring) (s:V->bool) x y.
        x IN ring_carrier(poly_ring k s) /\ y IN ring_carrier(poly_ring k s)
        ==> poly_mul k x y IN ring_carrier(poly_ring k s)`,
  MATCH_ACCEPT_TAC ABC_DECODER_JET_POLY_MUL_IN);;

let ABC_DECODER_ROBUST_POLY_SUB_IN = prove
 (`!(k:A ring) (s:V->bool) x y.
        x IN ring_carrier(poly_ring k s) /\ y IN ring_carrier(poly_ring k s)
        ==> poly_sub k x y IN ring_carrier(poly_ring k s)`,
  ASM_SMT_TAC[RING_SUB; POLY_RING_CLAUSES]);;

let ABC_DECODER_ROBUST_LIN_SUB = prove
 (`!(k:A ring) (vs:V->bool) (ws:W->bool) f x y.
        abc_polar_poly_linear k vs ws f /\
        x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs)
        ==> f (poly_sub k x y) = poly_sub k (f x) (f y)`,
  ASM_SMT_TAC[abc_polar_poly_linear; POLY_RING_IMP_POLYNOMIAL; ABC_DECODER_ROBUST_SUB_AS_ADD;
    ABC_DECODER_ROBUST_POLY_MUL_IN; POLY_CONST; RING_NEG; RING_1]);;

let ABC_DECODER_ROBUST_MUL_C_ONE = prove
 (`!(k:A ring) c.
        c IN ring_carrier k
        ==> poly_mul k (poly_const k c) (poly_1 k:(V->num)->A) = poly_const k
            c`,
  ASM_SMT_TAC[POLY_MUL_CONST; RING_POLYNOMIAL_1; poly_1; poly_const; FUN_EQ_THM; RING_MUL_RID;
    RING_MUL_RZERO]);;

let ABC_DECODER_ROBUST_LIN_CONST = prove
 (`!(k:A ring) (vs:V->bool) (ws:W->bool) f c.
        abc_polar_poly_linear k vs ws f /\ f (poly_1 k) = poly_1 k /\
        c IN ring_carrier k
        ==> f (poly_const k c) = poly_const k c`,
  ASM_SMT_TAC[abc_polar_poly_linear; ABC_DECODER_ROBUST_MUL_C_ONE;
    ABC_DECODER_ORBIT_PROOF_POLY_1_IN]);;

let ABC_DECODER_ROBUST_LIN_SUM = prove
 (`!(k:A ring) (vs:V->bool) (ws:W->bool) f (t:K->bool) g.
        abc_polar_poly_linear k vs ws f /\ FINITE t /\
        (!i. i IN t ==> g i IN ring_carrier(poly_ring k vs))
        ==> f (ring_sum (poly_ring k vs) t g) =
            ring_sum (poly_ring k ws) t (\i. f (g i))`,
  MATCH_ACCEPT_TAC ABC_POLAR_POLY_LINEAR_SUM);;

let ABC_DECODER_ROBUST_LIN_MUL_C = prove
 (`!(k:A ring) (vs:V->bool) (ws:W->bool) f g c.
        abc_polar_poly_linear k vs ws f /\
        g IN ring_carrier(poly_ring k vs) /\ c IN ring_carrier k
        ==> f (poly_mul k g (poly_const k c)) =
            poly_mul k (f g) (poly_const k c)`,
  ASM_SMT_TAC[abc_polar_poly_linear; ring_polynomial; POLY_RING_IMP_POLYNOMIAL;
    POLY_MUL_SYM; RING_POWERSERIES_CONST]);;

let ABC_DECODER_ROBUST_POLY_CONST_SUB = prove
 (`!(k:A ring) a b.
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> poly_const k (ring_sub k a b):(V->num)->A =
            poly_sub k (poly_const k a) (poly_const k b)`,
  ASM_SMT_TAC[poly_const; poly_sub; FUN_EQ_THM; RING_SUB_RZERO; RING_0]);;

let ABC_DECODER_ROBUST_MATMUL_REM = prove
 (`!p (S:V->bool) (cls:C->bool) (rws:R->bool) G (U:R->C->int).
        rmatrix_mul (poly_ring (integer_mod_ring p) S) cls rws cls G
          (rmatrix_map (poly_const (integer_mod_ring p)) rws cls U) =
        rmatrix_mul (poly_ring (integer_mod_ring p) S) cls rws cls G
          (rmatrix_map (poly_const (integer_mod_ring p)) rws cls
             (\e d. U e d rem &p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rmatrix_mul] THEN
  AP_TERM_TAC THEN ABS_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `j:C` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `e:R` THEN DISCH_TAC THEN ASM_SIMP_TAC[RMATRIX_MAP_COMPONENT] THEN
  ASM_SMT_TAC[POLY_RING_CLAUSES; ABC_DECODER_ROBUST_POLY_MUL_CONST_REM]);;

let ABC_DECODER_ROBUST_KRON_REM = prove
 (`!p (s1:K1->bool) (t1:L1->bool) (s2:K2->bool) (t2:L2->bool) a b.
        tr_matrix_kronecker (integer_mod_ring p) s1 t1 s2 t2 a b =
        tr_matrix_kronecker (integer_mod_ring p) s1 t1 s2 t2 a
          (\e d. b e d rem &p)`,
  REWRITE_TAC[tr_matrix_kronecker; INTEGER_MOD_RING;
      ABC_DECODER_ROBUST_MUL_REM]);;

let ABC_DECODER_ROBUST_KRON_ZERO = prove
 (`!(r:A ring) (s1:K1->bool) (t1:L1->bool) (s2:K2->bool) (t2:L2->bool) a.
        (!i j. i IN s1 /\ j IN t1 ==> a i j IN ring_carrier r)
        ==> tr_matrix_kronecker r s1 t1 s2 t2 a (rmatrix_0 r s2 t2) =
            rmatrix_0 r (s1 CROSS s2) (t1 CROSS t2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `(s1:K1->bool) CROSS (s2:K2->bool)`;
    `(t1:L1->bool) CROSS (t2:L2->bool)`] THEN
  ASM_SIMP_TAC[RMATRIX_0; TR_MATRIX_KRONECKER_IN_RMATRIX; RMATRIX_0_COMPONENT; RING_0;
    FORALL_PAIR_THM; IN_CROSS; TR_MATRIX_KRONECKER_COMPONENT; RING_MUL_RZERO]);;

let ABC_DECODER_ROBUST_ZMOD_SUB_IN = prove
 (`!p x y. prime p
           ==> ring_sub (integer_mod_ring p) x y IN
               ring_carrier(integer_mod_ring p)`,
  ASM_SIMP_TAC[PRIME_IMP_NZ; LE_1; ring_sub; INTEGER_MOD_RING; IN_ELIM_THM; INT_REM_POS;
    INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT]);;

let ABC_DECODER_ROBUST_MATMUL_SUM = prove
 (`!(k:A ring) (vs:V->bool) S1 (cls:C->bool) (rws:R->bool) G U d e.
     FINITE rws /\ vs SUBSET S1 /\
     (!d e. d IN cls /\ e IN rws ==> G d e IN ring_carrier(poly_ring k vs)) /\
     (!e d. e IN rws /\ d IN cls ==> U e d IN ring_carrier k) /\
     d IN cls /\ e IN cls
     ==> rmatrix_mul (poly_ring k S1) cls rws cls G
           (rmatrix_map (poly_const k) rws cls U) d e =
         ring_sum (poly_ring k vs) rws
           (\j. poly_mul k (G d j) (poly_const k (U j e)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (poly_ring k S1) rws
      (\j. poly_mul k ((G:C->R->(V->num)->A) d j)
             (poly_const k ((U:R->C->A) j e)))` THEN
  ASM_SMT_TAC[ABC_DECODER_ROBUST_SUM_SUB; ABC_DECODER_ROBUST_POLY_MUL_IN; POLY_CONST;
    RING_SUM_EQ; RMATRIX_MAP_COMPONENT; POLY_RING_CLAUSES]);;

let ABC_DECODER_ROBUST_ENTRY = prove
 (`!(k:A ring) (vs:V->bool) (ws:W->bool) S1 S2 f (cls:C->bool) (rws:R->bool)
    G U t d e.
     abc_polar_poly_linear k vs ws f /\ f (poly_1 k) = poly_1 k /\
     FINITE rws /\ vs SUBSET S1 /\ ws SUBSET S2 /\
     (!d e. d IN cls /\ e IN rws ==> G d e IN ring_carrier(poly_ring k vs)) /\
     (!e d. e IN rws /\ d IN cls ==> U e d IN ring_carrier k) /\
     t IN ring_carrier k /\ d IN cls /\ e IN cls
     ==> f (poly_sub k
              (rmatrix_mul (poly_ring k S1) cls rws cls G
                 (rmatrix_map (poly_const k) rws cls U) d e)
              (poly_const k t)) =
         poly_sub k
           (rmatrix_mul (poly_ring k S2) cls rws cls (\d e. f (G d e))
              (rmatrix_map (poly_const k) rws cls U) d e)
           (poly_const k t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!d e. d IN cls /\ e IN rws
          ==> (f:((V->num)->A)->((W->num)->A)) ((G:C->R->(V->num)->A) d e) IN
              ring_carrier(poly_ring k ws)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_polar_poly_linear];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_DECODER_ROBUST_MATMUL_SUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `ws:W->bool`; `S2:W->bool`; `cls:C->bool`;
    `rws:R->bool`;
    `\d e. (f:((V->num)->A)->((W->num)->A)) ((G:C->R->(V->num)->A) d e)`;
    `U:R->C->A`; `d:C`; `e:C`] ABC_DECODER_ROBUST_MATMUL_SUM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_ROBUST_LIN_SUB o lhand o
      snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[POLY_CONST; RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:V->bool`; `ws:W->bool`;
    `f:((V->num)->A)->((W->num)->A)`; `t:A`] ABC_DECODER_ROBUST_LIN_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_ROBUST_LIN_SUM o lhand o
      snd) THEN
  ASM_SMT_TAC[ABC_DECODER_ROBUST_POLY_MUL_IN; POLY_CONST; RING_SUM_EQ;
    ABC_DECODER_ROBUST_LIN_MUL_C]);;

let ABC_DECODER_ROBUST_ENTRY_IN = prove
 (`!(k:A ring) (vs:V->bool) S1 (cls:C->bool) (rws:R->bool) G U t d e.
     FINITE rws /\ vs SUBSET S1 /\
     (!d e. d IN cls /\ e IN rws ==> G d e IN ring_carrier(poly_ring k vs)) /\
     (!e d. e IN rws /\ d IN cls ==> U e d IN ring_carrier k) /\
     t IN ring_carrier k /\ d IN cls /\ e IN cls
     ==> poly_sub k
           (rmatrix_mul (poly_ring k S1) cls rws cls G
              (rmatrix_map (poly_const k) rws cls U) d e)
           (poly_const k t) IN ring_carrier(poly_ring k vs)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_ROBUST_MATMUL_SUM o lhand o
      lhand o snd) THEN
  ASM_SMT_TAC[ABC_DECODER_ROBUST_POLY_SUB_IN; POLY_CONST; RING_SUM]);;

let ABC_DECODER_ROBUST_DEG_ENTRY = prove
 (`!(k:A ring) (vs:V->bool) S1 (w:V->real) D (cls:C->bool) (rws:R->bool)
    G U t d e.
     &0 <= D /\ FINITE rws /\ vs SUBSET S1 /\
     (!d e. d IN cls /\ e IN rws
            ==> G d e IN ring_carrier(poly_ring k vs) /\
                abc_witt_deg k w D (G d e)) /\
     (!e d. e IN rws /\ d IN cls ==> U e d IN ring_carrier k) /\
     d IN cls /\ e IN cls
     ==> abc_witt_deg k w D
           (poly_sub k
              (rmatrix_mul (poly_ring k S1) cls rws cls G
                 (rmatrix_map (poly_const k) rws cls U) d e)
              (poly_const k t))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_ROBUST_MATMUL_SUM o lhand o
      rand o snd) THEN
  ASM_SMT_TAC[ABC_WITT_DEG_SUB; ABC_WITT_DEG_C; ABC_WITT_DEG_SUM; ABC_DECODER_ROBUST_POLY_MUL_IN;
    POLY_CONST; POLY_MUL_SYM; ring_polynomial; POLY_RING_IMP_POLYNOMIAL;
    ABC_WITT_DEG_C_MUL]);;

let ABC_DECODER_ROBUST_SUB_REM = prove
 (`!p x y. ring_sub (integer_mod_ring p) x y =
           ring_sub (integer_mod_ring p) (x rem &p) (y rem &p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_sub; INTEGER_MOD_RING; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(a:int == a') (mod n) /\ (b == b') (mod n)
    ==> (a + b == a' + b') (mod n)`) THEN
  REWRITE_TAC[INT_CONG_LREM; INT_CONG_RREM; GSYM INT_REM_EQ; INT_NEG_REM]);;

let ABC_DECODER_ROBUST_ZMOD_REM_IN = prove
 (`!p x. prime p ==> x rem &p IN ring_carrier(integer_mod_ring p)`,
  ASM_SIMP_TAC[PRIME_IMP_NZ; LE_1; INTEGER_MOD_RING; IN_ELIM_THM; INT_REM_POS; INT_LT_REM;
    INT_OF_NUM_EQ; INT_OF_NUM_LT]);;

let ABC_DECODER_ROBUST_PROBE_SUB = prove
 (`!p (S1:V->bool) (vs:V->bool) (cls:C->bool) (rws:R->bool) G Sf Sl d d'.
     prime p /\ FINITE rws /\ vs SUBSET S1 /\
     (!d e. d IN cls /\ e IN rws
            ==> G d e IN ring_carrier(poly_ring (integer_mod_ring p) vs)) /\
     d IN cls /\ d' IN cls
     ==> rmatrix_mul (poly_ring (integer_mod_ring p) S1) cls rws cls G
           (rmatrix_map (poly_const (integer_mod_ring p)) rws cls
              (rmatrix_sub (integer_mod_ring p) rws cls Sf Sl)) d d' =
         poly_sub (integer_mod_ring p)
           (rmatrix_mul (poly_ring (integer_mod_ring p) S1) cls rws cls G
              (rmatrix_map (poly_const (integer_mod_ring p)) rws cls Sf) d d')
           (rmatrix_mul (poly_ring (integer_mod_ring p) S1) cls rws cls G
              (rmatrix_map (poly_const (integer_mod_ring p)) rws cls Sl) d d')`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[ABC_DECODER_ROBUST_MATMUL_REM] THEN
  ASM_SIMP_TAC[ABC_DECODER_ROBUST_ZMOD_REM_IN;
    ISPECL [`integer_mod_ring p`; `vs:V->bool`]
      ABC_DECODER_ROBUST_MATMUL_SUM] THEN
  SUBST1_TAC(SYM(ISPECL [`integer_mod_ring p`; `vs:V->bool`]
    (el 5 (CONJUNCTS POLY_RING_CLAUSES)))) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_ROBUST_POLY_MUL_IN; POLY_CONST; ABC_DECODER_ROBUST_ZMOD_REM_IN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:R` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RMATRIX_SUB_COMPONENT] THEN
  SUBGOAL_THEN
   `ring_sub (integer_mod_ring p) ((Sf:R->C->int) j d') ((Sl:R->C->int) j d')
    rem &p =
    ring_sub (integer_mod_ring p) (Sf j d' rem &p) (Sl j d' rem &p)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `(Sf:R->C->int) j d'`; `(Sl:R->C->int) j d'`]
      ABC_DECODER_ROBUST_ZMOD_SUB_IN) THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; IN_ELIM_THM; PRIME_IMP_NZ; LE_1] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INT_REM_LT; GSYM ABC_DECODER_ROBUST_SUB_REM];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_ROBUST_POLY_CONST_SUB; ABC_DECODER_ROBUST_ZMOD_REM_IN;
    RING_SUB_LDISTRIB; POLY_CONST; POLY_RING_CLAUSES]);;

let ABC_DECODER_ROBUST_ONE_CONST = prove
 (`!(k:A ring) (S:V->bool) (cls:C->bool) d d'.
        d IN cls /\ d' IN cls
        ==> poly_const k (rmatrix_1 k cls d d') =
            rmatrix_1 (poly_ring k S) cls d d'`,
  ASM_SMT_TAC[RMATRIX_1_COMPONENT; POLY_RING_CLAUSES; poly_1; poly_0]);;

let ABC_DECODER_ROBUST_INFLATE_IN = prove
 (`!p s q a n (cls:C->bool) (rws:R->bool) FF x y.
        (!d e. d IN cls /\ e IN rws
               ==> ring_polynomial (integer_mod_ring p) (FF d e)) /\
        x IN cartesian_product {j:num | j < n}
               (\i. abc_decoder_aperture p s q a) CROSS cls /\
        y IN cartesian_product {j:num | j < n}
               (\i. abc_decoder_ambient p s q) CROSS rws
        ==> abc_decoder_inflate (integer_mod_ring p) {j:num | j < n}
              (abc_decoder_aperture p s q a) (abc_decoder_ambient p s q)
              cls rws I I FF x y IN ring_carrier(integer_mod_ring p)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[abc_decoder_inflate; RESTRICTION_DEFINED; IN_CROSS;
               abc_decoder_coeff_row] THEN
  MATCH_MP_TAC ABC_DECODER_INFLATE_COEFF_POLY_IN THEN
  MATCH_MP_TAC RING_POLYNOMIAL_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[abc_decoder_test_monomial;
                GSYM ABC_DECODER_INFLATE_IN_POLY_UNIV] THEN
    MATCH_MP_TAC ABC_DECODER_INFLATE_MONO_IN THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT; RING_1; I_O_ID; I_THM; FINITE_SUBSET; FINITE_ABC_DECODER_SLOT;
      ABC_DECODER_APERTURE_VARS];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ABC_DECODER_ROBUST_MATMUL_POLY = prove
 (`!(k:A ring) (S:V->bool) (cls:C->bool) (rws:R->bool) G M d e.
        d IN cls /\ e IN cls
        ==> ring_polynomial k
              (rmatrix_mul (poly_ring k S) cls rws cls G M d e)`,
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; POLY_RING_IMP_POLYNOMIAL; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Robust decoding for the packets of frames.                                *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_FRAME_DATA_ROBUST = prove
 (`!(sigu:X->bool) (labu:L->bool) (altu:Alt->bool) (rowu:R->bool)
    (colu:C->bool) p s point q a frame.
        prime p /\ ~(p = 2) /\ abc_decoder_orbit p s point /\
        abc_decoder_frame_data p s point q a frame /\ &0 <= a /\ a <= &1
        ==> abc_decoder_packet_robust sigu labu altu rowu colu s p
              (abc_decoder_frame_data_packet p s q a frame) a q`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_DECODER_ORBIT_IMP) THEN
  REWRITE_TAC[abc_decoder_packet_robust] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `sigs:X->bool`; `labs:L->bool`; `alts:Alt->bool`;
    `rws:R->bool`; `cls:C->bool`; `A:num->X->int`; `z:L->X->int`;
    `S:L->Alt->R->C->int`; `first:Alt`; `D:real`; `degree:real`;
    `radius:real`; `beta:real`;
    `Tr:((X#num->num)->int)->((num#num->num)->int)`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[abc_decoder_has_decode; abc_decoder_frame_data_packet;
              ABC_DECODER_PACKET_ACCESSORS] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC) THEN
  (MP_TAC(SPEC_ALL ABC_DECODER_EXISTS_TRANSFER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `tr:((X#num->num)->int)->((num#((num#num)#num)->num)->int)`
    (CONJUNCTS_THEN2 (LABEL_TAC "tl")
      (CONJUNCTS_THEN2 (LABEL_TAC "t1") (LABEL_TAC "tres")))) THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(target:L) IN labs`)) THEN
  REWRITE_TAC[abc_has_cert; ABC_DECODER_ROBUST_CROSS_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:C->R->(X#num->num)->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "gin") (CONJUNCTS_THEN2 (LABEL_TAC "gdeg")
      (CONJUNCTS_THEN2 (LABEL_TAC "gdiff") (LABEL_TAC "gid")))))) THEN
  (SUBGOAL_THEN
   `(!v. v IN abc_decoder_aperture p s q a
         ==> abc_decoder_mon_decode s (abc_decoder_mon_code s v) = v) /\
    (!v. v IN abc_decoder_ambient p s q
         ==> abc_decoder_mon_decode s (abc_decoder_mon_code s v) = v)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_MON_DECODE_CODE; ABC_DECODER_APERTURE_VARS;
     ABC_DECODER_AMBIENT_VARS];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `FF = \d e. (tr:((X#num->num)->int)->((num#((num#num)#num)->num)->int))
                 ((G:C->R->(X#num->num)->int) d e)` THEN
  SUBGOAL_THEN
   `!d e. d IN cls /\ e IN rws
          ==> (FF:C->R->(num#((num#num)#num)->num)->int) d e IN
              ring_carrier(poly_ring (integer_mod_ring p)
                             ({j:num | j < n} CROSS abc_decoder_slot s))`
  (LABEL_TAC "ffin") THENL
   [ASM_SMT_TAC[abc_polar_poly_linear];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!i (U:R->C->int) (Yt:C->C->int).
      i IN labs /\
      (!e d. e IN rws /\ d IN cls ==> U e d IN ring_carrier(integer_mod_ring
          p)) /\
      (!d d'. d IN cls /\ d' IN cls
              ==> Yt d d' IN ring_carrier(integer_mod_ring p)) /\
      (!d d'. d IN cls /\ d' IN cls
              ==> abc_witt_jet p s (integer_mod_ring p)
                    (\x. ring_of_int (abc_witt_w p s (integer_mod_ring p))
                                     ((z:L->X->int) i x))
                    radius
                    (poly_sub (integer_mod_ring p)
                       (rmatrix_mul (abc_witt_wp (integer_mod_ring p) s)
                          cls rws cls (G:C->R->(X#num->num)->int)
                          (rmatrix_map (poly_const (integer_mod_ring p))
                             rws cls U) d d')
                       (poly_const (integer_mod_ring p) (Yt d d')))
                    (poly_0 (integer_mod_ring p)))
      ==> !d d'. d IN cls /\ d' IN cls
                 ==> abc_decoder_residual p s n point q
                       (\j. group_mul (abc_decoder_g s integer_ring)
                              ((mask:num->num->num->int) j)
                              (abc_decoder_central integer_ring s
                                 (isum sigs (\x. (A:num->X->int) j x * z i x))))
                       radius
                       (poly_sub (integer_mod_ring p)
                          (rmatrix_mul (poly_ring (integer_mod_ring p)
                                          (:num#((num#num)#num)))
                             cls rws cls
                             (FF:C->R->(num#((num#num)#num)->num)->int)
                             (rmatrix_map (poly_const (integer_mod_ring p))
                                rws cls U) d d')
                          (poly_const (integer_mod_ring p) (Yt d d')))`
  (LABEL_TAC "res") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `(sigs:X->bool) CROSS {h:num | h < s}`;
      `{j:num | j < n} CROSS abc_decoder_slot s`;
      `{v:X#num | SND v < s}`; `(:num#((num#num)#num))`;
      `tr:((X#num->num)->int)->((num#((num#num)#num)->num)->int)`;
      `cls:C->bool`; `rws:R->bool`; `G:C->R->(X#num->num)->int`;
      `U:R->C->int`; `(Yt:C->C->int) d d'`; `d:C`; `d':C`]
          ABC_DECODER_ROBUST_ENTRY) THEN
    ASM_SIMP_TAC[SUBSET_UNIV] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "tres" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(sigs:X->bool) CROSS {h:num | h < s} SUBSET {v:X#num | SND v
        < s}`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SMT_TAC[ABC_DECODER_ROBUST_ENTRY_IN; ABC_DECODER_ROBUST_DEG_ENTRY; ABC_WITT_DEG_MONO;
      abc_witt_wp];
    ALL_TAC]) THEN
  (EXISTS_TAC
   `RESTRICTION
      (cartesian_product {j:num | j < n}
         (\j. IMAGE (abc_decoder_mon_code s) (abc_decoder_aperture p s q a))
       CROSS (cls:C->bool))
      (\x. RESTRICTION
         (cartesian_product {j:num | j < n}
            (\j. IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s q))
          CROSS (rws:R->bool))
         (\y. abc_decoder_inflate (integer_mod_ring p) {j:num | j < n}
                (abc_decoder_aperture p s q a) (abc_decoder_ambient p s q)
                cls rws I I (FF:C->R->(num#((num#num)#num)->num)->int)
                (RESTRICTION {j:num | j < n}
                   (\j. abc_decoder_mon_decode s (FST x j)),SND x)
                (RESTRICTION {j:num | j < n}
                   (\j. abc_decoder_mon_decode s (FST y j)),SND y)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RMATRIX_RESTRICTION; FORALL_PAIR_THM; IN_CROSS] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ROBUST_INFLATE_IN THEN
    ASM_SIMP_TAC[IN_CROSS] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL];
      CONJ_TAC THEN MATCH_MP_TAC ABC_DECODER_ROBUST_TUPLE_INV_IN THEN
      EXISTS_TAC `abc_decoder_mon_code s` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC) THEN
  (ABBREV_TAC
   `gi = \j. group_mul (abc_decoder_g s integer_ring)
              ((mask:num->num->num->int) j)
              (abc_decoder_central integer_ring s
                 (isum (sigs:X->bool)
                    (\x. (A:num->X->int) j x * (z:L->X->int) i x)))` THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> (gi:num->num->num->int) j IN
            group_carrier(abc_decoder_g s integer_ring)`
  (LABEL_TAC "ggin") THENL
   [ASM_SMT_TAC[GROUP_MUL; ABC_DECODER_CENTRAL_IN; INTEGER_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j v b. j < n /\ v IN abc_decoder_ambient p s q /\
            b IN abc_decoder_aperture p s q a
            ==> (P:num->idx->idx->int) j (abc_decoder_mon_code s v)
                  (abc_decoder_mon_code s b) IN
                ring_carrier(integer_mod_ring p)`
  (LABEL_TAC "pin") THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j v b. j < n /\ ~(j IN J) /\ v IN abc_decoder_ambient p s q /\
            b IN abc_decoder_aperture p s q a
            ==> (P:num->idx->idx->int) j (abc_decoder_mon_code s v)
                  (abc_decoder_mon_code s b) =
                frame ((gi:num->num->num->int) j) v b`
  (LABEL_TAC "pagree") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "gi" THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; RESTRICTION_DEFINED];
    ALL_TAC] THEN
  CONJ_TAC) THENL
  [(X_GEN_TAC `l:Alt` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`;
    `point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int`;
    `q:num`; `a:real`;
    `frame:(num->num->int)->((num#num)#num->num)->((num#num)#num->num)->int`;
    `beta:real`; `radius:real`; `n:num`;
    `gi:num->num->num->int`;
    `rws:R->bool`; `cls:C->bool`;
    `FF:C->R->(num#((num#num)#num)->num)->int`;
    `rmatrix_sub (integer_mod_ring p) (rws:R->bool) (cls:C->bool)
       ((S:L->Alt->R->C->int) i first) (S i l)`;
    `rmatrix_0 (integer_mod_ring p) (cls:C->bool) cls`;
    `\j v b. (P:num->idx->idx->int) j (abc_decoder_mon_code s v)
               (abc_decoder_mon_code s b)`;
    `J:num->bool`] ABC_DECODER_READ_JETS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_SUB_COMPONENT; ABC_DECODER_ROBUST_ZMOD_SUB_IN;
       RMATRIX_0_COMPONENT;
                 RING_0] THEN
    EXPAND_TAC "gi" THEN USE_THEN "res" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RMATRIX_SUB_COMPONENT; ABC_DECODER_ROBUST_ZMOD_SUB_IN;
        RING_0] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM poly_0; abc_witt_jet; abc_witt_wp;
      ABC_DECODER_TRANSFER_POLY_SUB_0; ABC_DECODER_ROBUST_MATMUL_POLY] THEN
    MP_TAC(ISPECL [`p:num`; `{v:X#num | SND v < s}`;
      `(sigs:X->bool) CROSS {h:num | h < s}`; `cls:C->bool`; `rws:R->bool`;
      `G:C->R->(X#num->num)->int`; `(S:L->Alt->R->C->int) i first`;
      `(S:L->Alt->R->C->int) i l`; `d:C`; `d':C`]
          ABC_DECODER_ROBUST_PROBE_SUB) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "gdiff" (MP_TAC o SPECL [`i:L`; `l:Alt`; `d:C`; `d':C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[abc_witt_jet; abc_witt_wp]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `n:num`; `abc_decoder_ambient p s q`;
    `abc_decoder_aperture p s q a`; `abc_decoder_mon_code s`;
    `abc_decoder_mon_decode s`; `rws:R->bool`; `cls:C->bool`;
    `abc_decoder_inflate (integer_mod_ring p) {j:num | j < n}
       (abc_decoder_aperture p s q a) (abc_decoder_ambient p s q)
       (cls:C->bool) (rws:R->bool) I I
       (FF:C->R->(num#((num#num)#num)->num)->int)`;
    `P:num->idx->idx->int`;
    `rmatrix_sub (integer_mod_ring p) (rws:R->bool) (cls:C->bool)
       ((S:L->Alt->R->C->int) i first) (S i l)`;
    `rmatrix_0 (integer_mod_ring p) (cls:C->bool) cls`;
    `abc_decoder_test_proj p s q a`] ABC_DECODER_ROBUST_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_0_COMPONENT; RING_0]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ABC_DECODER_ROBUST_KRON_ZERO THEN
  SIMP_TAC[TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RING_PRODUCT]);
   (DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!d d'. d IN cls /\ d' IN cls
           ==> rmatrix_1 (integer_mod_ring p) (cls:C->bool) d d' IN
               ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_1_COMPONENT; RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`;
    `point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int`;
    `q:num`; `a:real`;
    `frame:(num->num->int)->((num#num)#num->num)->((num#num)#num->num)->int`;
    `beta:real`; `radius:real`; `n:num`;
    `gi:num->num->num->int`;
    `rws:R->bool`; `cls:C->bool`;
    `FF:C->R->(num#((num#num)#num)->num)->int`;
    `\e d. (S:L->Alt->R->C->int) target first e d rem &p`;
    `rmatrix_1 (integer_mod_ring p) (cls:C->bool)`;
    `\j v b. (P:num->idx->idx->int) j (abc_decoder_mon_code s v)
               (abc_decoder_mon_code s b)`;
    `J:num->bool`] ABC_DECODER_READ_JETS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_DECODER_ROBUST_ZMOD_REM_IN] THEN
    EXPAND_TAC "gi" THEN USE_THEN "res" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[ABC_DECODER_ROBUST_ZMOD_REM_IN] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_wp; GSYM ABC_DECODER_ROBUST_MATMUL_REM;
      ETA_AX] THEN
    ASM_SMT_TAC[abc_witt_jet; ABC_DECODER_TRANSFER_POLY_SUB_0; ABC_DECODER_ROBUST_MATMUL_POLY;
      RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_CONST; abc_witt_wp; ABC_DECODER_ROBUST_ONE_CONST];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `n:num`; `abc_decoder_ambient p s q`;
    `abc_decoder_aperture p s q a`; `abc_decoder_mon_code s`;
    `abc_decoder_mon_decode s`; `rws:R->bool`; `cls:C->bool`;
    `abc_decoder_inflate (integer_mod_ring p) {j:num | j < n}
       (abc_decoder_aperture p s q a) (abc_decoder_ambient p s q)
       (cls:C->bool) (rws:R->bool) I I
       (FF:C->R->(num#((num#num)#num)->num)->int)`;
    `P:num->idx->idx->int`;
    `\e d. (S:L->Alt->R->C->int) target first e d rem &p`;
    `rmatrix_1 (integer_mod_ring p) (cls:C->bool)`;
    `abc_decoder_test_proj p s q a`] ABC_DECODER_ROBUST_TRANSPORT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ABC_DECODER_ROBUST_KRON_REM] THEN
      REWRITE_TAC[])]);;

(* ------------------------------------------------------------------------- *)
(* A strong packet at every prime (used at p = 2), and the decoder           *)
(* specification.                                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ROBUST_TRIVIAL_STRONG = prove
 (`!s p a q.
        prime p /\ 2 <= s /\ &0 < a /\ a <= &1 / &4
        ==> abc_decoder_packet_strong s p
              ({Ixn 0},{Ixn 0},rmatrix_1 (integer_mod_ring p) {Ixn 0},
               (\g:num->num->int. rmatrix_1 (integer_mod_ring p) {Ixn 0}))
              a q`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[abc_decoder_packet_strong; abc_decoder_packet; ABC_DECODER_PACKET_ACCESSORS;
    FINITE_SING; NOT_INSERT_EMPTY; RMATRIX_1; RMATRIX_MUL_LID; CARD_SING] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE_1; real_div; REAL_MUL_ASSOC; REAL_LE_RDIV_EQ];
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `sg:real` THEN STRIP_TAC THEN
  EXISTS_TAC
   `\g:num->num->int.
      group_carrier(FST(free_module (integer_mod_ring p) {Ixn 0}))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_CARRIER; MODULE_FREE_MODULE];
    ASM_SIMP_TAC[RVECTOR_FREE_MODULE; FINITE_SING; RMATRIX_APPLY];
    ASM_SMT_TAC[SUBMODULE_GENERATED_CARRIER; MODULE_DIMENSION_FREE_MODULE;
      FIELD_IMP_NONTRIVIAL_RING; FIELD_INTEGER_MOD_RING; FINITE_SING; CARD_SING; REAL_LE_MUL;
        REAL_POW_LE; REAL_LE_DIV];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `\v:idx. poly_const (integer_mod_ring p)
                (rmatrix_1 (integer_mod_ring p) {Ixn 0} v b):(1->num)->int` THEN
    ASM_SMT_TAC[RMATRIX_1_COMPONENT; RING_1; POLY_CONST; POLY_DEG_CONST; POLY_EVAL_CONST;
      RESTRICTION_IN_FREE_MODULE; FINITE_SING;
      ABC_DECODER_INFLATE_POLY_COEFF_IN; POLY_TAYLOR_SHIFT_IN_CARRIER]]);;

let ABC_DECODER_DECODER = prove
 (`!(sigu:X->bool) (labu:L->bool) (altu:Alt->bool) (rowu:R->bool)
    (colu:C->bool).
   !s. 2 <= s
       ==> !a. &0 < a /\ a <= &1 / &4
               ==> !q. s EXP 3 <= q
                       ==> ?P. abc_decoder_packet_sys_strong s P a q /\
                               !p. prime p /\ ~(p = 2)
                                   ==> abc_decoder_packet_robust
                                         sigu labu altu rowu colu s p (P p)
                                         a q`,
  REPEAT GEN_TAC THEN
  LABEL_TAC "ho" ABC_DECODER_ORBIT_STATEMENT THEN
  LABEL_TAC "hf" ABC_DECODER_FRAME_REALIZE THEN
  DISCH_TAC THEN X_GEN_TAC `a:real` THEN STRIP_TAC THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. ?P. prime p
            ==> abc_decoder_packet_strong s p P a q /\
                (~(p = 2)
                 ==> abc_decoder_packet_robust (sigu:X->bool) (labu:L->bool)
                       (altu:Alt->bool) (rowu:R->bool) (colu:C->bool)
                       s p P a q)`
  MP_TAC THENL
   [X_GEN_TAC `p:num` THEN ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `p = 2` THENL
     [ASM_MESON_TAC[ABC_DECODER_ROBUST_TRIVIAL_STRONG];
      ASM_REWRITE_TAC[]] THEN
    USE_THEN "ho" (MP_TAC o SPECL [`p:num`; `s:num`]) THEN
    ASM_SMT_TAC[ABC_DECODER_FRAME_DATA_ROBUST];
    REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
    REWRITE_TAC[abc_decoder_packet_sys_strong] THEN MESON_TAC[]]);;
