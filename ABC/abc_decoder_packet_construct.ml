(* ========================================================================= *)
(* Constructing frames (paper, section 6.2). At a mask g a coefficient       *)
(* functional takes a test polynomial, translates it by g and reads one      *)
(* coefficient (abc_decoder_orbit_gen); the packet                           *)
(* abc_decoder_orbit_packet_span spans these functionals over the aperture.  *)
(* On the ambient monomials the coefficient functionals form a basis,        *)
(* unitriangular for the Carnot weight; restricted to the aperture this      *)
(* persists, so a frame exists whose columns lie in the packet               *)
(* (ABC_DECODER_ORBIT_EXISTS_FRAME_DATA, ABC_DECODER_ORBIT_FRAME_COL_MEM).   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_decoder_packet_frame.ml. abc_decoder_orbit_gen p s *)
(*   point q g m is a vector of rvector (integer_mod_ring p)                 *)
(*   (abc_decoder_ambient p s q) (RESTRICTION to the ambient set).           *)
(* - abc_decoder_orbit_packet_span p s point q a g is a set, the module_span *)
(*   in free_module (integer_mod_ring p) (abc_decoder_ambient p s q) of the  *)
(*   functionals abc_decoder_orbit_gen p s point q g m, m in the aperture    *)
(*   (Algebra/modules.ml); it is a submodule                                 *)
(*   (ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE). Its dimension is             *)
(*   module_dimension of submodule_generated, as in                          *)
(*   ABC/abc_decoder_packet_strong.ml; the order of submodules is SUBSET.    *)
(* - The column b of the frame at g is the vector RESTRICTION of the         *)
(*   function v |-> frame g v b to the ambient set.                          *)
(* - The existence of frames is the existence of frame with                  *)
(*   abc_decoder_frame_data p s point q a frame.                             *)
(* - The typing is explicit: the orbit, g in the group, b in the aperture, m *)
(*   an exponent vector supported in the slots.                              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_packet_frame.ml";;
needs "Tensor/tr_shared_matrix_block_unitriangular.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Coefficient functionals and the packet they span.                         *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_orbit_gen = new_definition
 `abc_decoder_orbit_gen (p:num) (s:num)
    (point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int)
    (q:num) (g:num->num->int) (m:(num#num)#num->num) =
   RESTRICTION (abc_decoder_ambient p s q) (\v.
     poly_extend (integer_mod_ring p,
                  poly_ring (integer_mod_ring p) (:(num#num)#num))
       (poly_const (integer_mod_ring p)) (point g)
       (tr_mv_polynomial_monomial (integer_mod_ring p) v
          (ring_1 (integer_mod_ring p))) m)`;;

let abc_decoder_orbit_packet_span = new_definition
 `abc_decoder_orbit_packet_span (p:num) (s:num)
    (point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int)
    (q:num) (a:real) (g:num->num->int) =
   module_span (integer_mod_ring p)
     (free_module (integer_mod_ring p) (abc_decoder_ambient p s q))
     (IMAGE (abc_decoder_orbit_gen p s point q g)
            (abc_decoder_aperture p s q a))`;;

let ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE = prove
 (`!p s point q a g.
        submodule (integer_mod_ring p)
          (free_module (integer_mod_ring p) (abc_decoder_ambient p s q))
          (abc_decoder_orbit_packet_span p s point q a g)`,
  SIMP_TAC[abc_decoder_orbit_packet_span; SUBMODULE_MODULE_SPAN;
    MODULE_FREE_MODULE]);;

let ABC_DECODER_ORBIT_GEN_IN = prove
 (`!p s point q g m.
        prime p
        ==> abc_decoder_orbit_gen p s point q g m IN
            rvector (integer_mod_ring p) (abc_decoder_ambient p s q)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_decoder_orbit_gen; RVECTOR_RESTRICTION] THEN
  ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; POLY_EXTEND]);;

let ABC_DECODER_ORBIT_FINRANK_PACKET_SPAN_LE = prove
 (`!p s point q a g.
        prime p
        ==> module_dimension (integer_mod_ring p)
              (submodule_generated (integer_mod_ring p)
                 (free_module (integer_mod_ring p) (abc_decoder_ambient p s q))
                 (abc_decoder_orbit_packet_span p s point q a g)) <=
            CARD (abc_decoder_aperture p s q a)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `CARD (IMAGE (abc_decoder_orbit_gen p s point q g)
                (abc_decoder_aperture p s q a))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[abc_decoder_orbit_packet_span; GSYM module_dim] THEN
    ASM_SMT_TAC[SUBMODULE_SPANNING_CARD_GE_DIMENSION; FIELD_INTEGER_MOD_RING;
      MODULE_FREE_MODULE; FINITE_IMAGE;
      FINITE_ABC_DECODER_APERTURE];
    ASM_SIMP_TAC[CARD_IMAGE_LE; FINITE_ABC_DECODER_APERTURE]]);;

let ABC_DECODER_ORBIT_GEN_MEM = prove
 (`!p s point q a g m.
        abc_decoder_orbit p s point /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        monomial_vars m SUBSET abc_decoder_slot s /\
        abc_witt_weight (abc_decoder_small_wt p) m <= a * &q * &p pow (s - 1)
        ==> abc_decoder_orbit_gen p s point q g m IN
            abc_decoder_orbit_packet_span p s point q a g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_decoder_orbit_packet_span] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_DECODER_ORBIT_IMP) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`;
    `FST(free_module (integer_mod_ring p) (abc_decoder_ambient p s q))`;
    `SND(free_module (integer_mod_ring p) (abc_decoder_ambient p s q))`;
    `IMAGE (abc_decoder_orbit_gen p s point q g)
           (abc_decoder_aperture p s q a)`] MODULE_SPAN_SUPERSET) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RVECTOR_FREE_MODULE; FINITE_ABC_DECODER_AMBIENT; SUBSET;
      FORALL_IN_IMAGE; ABC_DECODER_ORBIT_GEN_IN];
    REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[FUN_IN_IMAGE; abc_decoder_aperture;
      IN_ELIM_THM]]);;

let ABC_DECODER_ORBIT_PACKET_SPAN_MONO = prove
 (`!p s point q a a' g.
        a <= a'
        ==> abc_decoder_orbit_packet_span p s point q a g SUBSET
            abc_decoder_orbit_packet_span p s point q a' g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_decoder_orbit_packet_span] THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN
  MATCH_MP_TAC IMAGE_SUBSET THEN
  REWRITE_TAC[abc_decoder_aperture] THEN
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_RMUL; REAL_LE_MUL; REAL_POW_LE]);;

let ABC_DECODER_CONSTRUCT_GROUP_SUM_SMUL = prove
 (`!(r:A ring) G (e:A->B->B) n (s:K->bool) u y.
        submodule r (G,e) n /\
        (!k. k IN s ==> u k IN ring_carrier r /\ y k IN n)
        ==> group_sum G s (\k. e (u k) (y k)) IN n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:B. x IN n`; `G:B group`; `s:K->bool`;
    `\k:K. (e:A->B->B) (u k) (y k)`] GROUP_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let ABC_DECODER_CONSTRUCT_SUBMODULE_ID = prove
 (`!(r:A ring) (M:B group#(A->B->B)) n.
        submodule r M n ==> group_id(FST M) IN n`,
  SIMP_TAC[submodule; subgroup_of]);;

let ABC_DECODER_CONSTRUCT_SUBMODULE_SUBSET = prove
 (`!(r:A ring) (M:B group#(A->B->B)) n.
        submodule r M n ==> n SUBSET group_carrier(FST M)`,
  SIMP_TAC[submodule; subgroup_of]);;

(* A linear combination of vectors of a submodule of a free module, written  *)
(* coordinate by coordinate, lies in the submodule.                          *)

let ABC_DECODER_CONSTRUCT_COMBINATION = prove
 (`!(r:A ring) (k:K->bool) (J:L->bool) Bm (y:L->K->A) (c:L->A).
        FINITE J /\ submodule r (free_module r k) Bm /\
        (!b. b IN J ==> c b IN ring_carrier r /\ y b IN Bm)
        ==> RESTRICTION k (\u. ring_sum r J (\b. ring_mul r (c b) (y b u))) IN
            Bm`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION k
      (\u. ring_sum r J (\b. ring_mul r ((c:L->A) b) ((y:L->K->A) b u))) =
    group_sum (FST(free_module r k)) J
      (\b. SND(free_module r k) (c b) (y b))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`FST(free_module (r:A ring) (k:K->bool))`; `J:L->bool`;
        `\b. SND(free_module (r:A ring) (k:K->bool)) ((c:L->A) b)
               ((y:L->K->A) b)`] GROUP_SUM) THEN
      SIMP_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM; IN];
      X_GEN_TAC `u:K` THEN DISCH_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FREE_MODULE_GROUP_SUM_APPLY o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[MODULE_SMUL_GEN; MODULE_FREE_MODULE;
         ABC_DECODER_CONSTRUCT_SUBMODULE_SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[FREE_MODULE; RESTRICTION]];
    ASM_SMT_TAC[ABC_DECODER_CONSTRUCT_GROUP_SUM_SMUL]]);;

let ABC_DECODER_ORBIT_POINT_MAT_IN = prove
 (`!p s point q g.
        abc_decoder_orbit_point_mat p s point q g IN
        rmatrix (integer_mod_ring p) (abc_decoder_ambient p s q)
                (abc_decoder_ambient p s q)`,
  REWRITE_TAC[abc_decoder_orbit_point_mat; RMATRIX_RESTRICTION] THEN
  ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; POLY_EXTEND]);;

let ABC_DECODER_ORBIT_FRAME_COL_MEM = prove
 (`!p s point q a frame g b.
        abc_decoder_orbit p s point /\
        abc_decoder_frame_data p s point q a frame /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        b IN abc_decoder_aperture p s q a
        ==> RESTRICTION (abc_decoder_ambient p s q) (\v. frame g v b) IN
            abc_decoder_orbit_packet_span p s point q a g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_DECODER_ORBIT_IMP) THEN
  UNDISCH_TAC `abc_decoder_frame_data p s point q a frame` THEN
  REWRITE_TAC[abc_decoder_frame_data] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fr")
    (CONJUNCTS_THEN2 (LABEL_TAC "li") (LABEL_TAC "lift")))) THEN
  USE_THEN "lift" (MP_TAC o SPECL
   [`g:num->num->int`;
    `(frame:(num->num->int)->((num#num)#num->num)->((num#num)#num->num)->int)
       g`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "fr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `Q:((num#num)#num->num)->((num#num)#num->num)->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "qin")
      (CONJUNCTS_THEN2 (LABEL_TAC "hq") MP_TAC))) THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "vanish") THEN
  ABBREV_TAC
   `yv = \v:(num#num)#num->num.
          if abc_witt_weight (abc_decoder_small_wt p) v <=
             a * &q * &p pow (s - 1)
          then abc_decoder_orbit_gen p s point q g v
          else group_id (FST(free_module (integer_mod_ring p)
                                         (abc_decoder_ambient p s q)))` THEN
  SUBGOAL_THEN
   `!v. v IN abc_decoder_ambient p s q
        ==> (yv:((num#num)#num->num)->((num#num)#num->num)->int) v IN
            abc_decoder_orbit_packet_span p s point q a g`
  (LABEL_TAC "yspan") THENL
   [ASM_SMT_TAC[ABC_DECODER_ORBIT_GEN_MEM; ABC_DECODER_AMBIENT_VARS;
      ABC_DECODER_CONSTRUCT_SUBMODULE_ID;
      ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN abc_decoder_ambient p s q
        ==> (Q:((num#num)#num->num)->((num#num)#num->num)->int) v b IN
            ring_carrier (integer_mod_ring p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RMATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (abc_decoder_ambient p s q)
      (\v.
          (frame:(num->num->int)->((num#num)#num->num)->((num#num)#num->num)->int)
             g v b) =
    RESTRICTION (abc_decoder_ambient p s q)
      (\u. ring_sum (integer_mod_ring p) (abc_decoder_ambient p s q)
             (\v. ring_mul (integer_mod_ring p) (Q v b)
                    ((yv:((num#num)#num->num)->((num#num)#num->num)->int)
                       v u)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `u:(num#num)#num->num` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "hq" (fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o
        RATOR_CONV) [th]) THEN
    ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:(num#num)#num->num` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `abc_decoder_orbit_point_mat p s point q g u v IN
      ring_carrier (integer_mod_ring p)`
    MP_TAC THENL
     [ASM_SIMP_TAC[REWRITE_RULE[IN_RMATRIX] ABC_DECODER_ORBIT_POINT_MAT_IN];
      ALL_TAC] THEN
    EXPAND_TAC "yv" THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[abc_decoder_orbit_gen; abc_decoder_orbit_point_mat;
      RESTRICTION; FREE_MODULE] THEN
    ASM_SMT_TAC[RING_MUL_SYM; REAL_NOT_LE; RING_MUL_RZERO];
    ASM_SIMP_TAC[ABC_DECODER_CONSTRUCT_COMBINATION; FINITE_ABC_DECODER_AMBIENT;
      ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE]]);;

(* ------------------------------------------------------------------------- *)
(* Existence of frames.                                                      *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_TRI = prove
 (`!p s point g n m.
        abc_decoder_orbit p s point /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        monomial_vars n SUBSET abc_decoder_slot s /\
        monomial_vars m SUBSET abc_decoder_slot s /\
        abc_witt_weight (abc_decoder_carnot p) n <=
        abc_witt_weight (abc_decoder_carnot p) m
        ==> poly_extend (integer_mod_ring p,
                         poly_ring (integer_mod_ring p) (:(num#num)#num))
              (poly_const (integer_mod_ring p)) (point g)
              (tr_mv_polynomial_monomial (integer_mod_ring p) n
                 (ring_1 (integer_mod_ring p))) m =
            if n = m then ring_1 (integer_mod_ring p)
            else ring_0 (integer_mod_ring p)`,
  ASM_SMT_TAC[abc_decoder_orbit]);;

let ABC_DECODER_ORBIT_POINT_MAT_UNITRI = prove
 (`!p s point q g (t:((num#num)#num->num)->bool).
        abc_decoder_orbit p s point /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        t SUBSET abc_decoder_ambient p s q
        ==> tr_matrix_block_unitriangular (integer_mod_ring p) t
              (abc_decoder_orbit_point_mat p s point q g)
              (\u v. --(abc_witt_weight (abc_decoder_carnot p) u) <
                     --(abc_witt_weight (abc_decoder_carnot p) v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_matrix_block_unitriangular] THEN
  MAP_EVERY X_GEN_TAC [`u:(num#num)#num->num`; `v:(num#num)#num->num`] THEN
  REWRITE_TAC[REAL_NOT_LT; REAL_LE_NEG2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:(num#num)#num->num) IN abc_decoder_ambient p s q /\
                v IN abc_decoder_ambient p s q` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[abc_decoder_orbit_point_mat; RESTRICTION] THEN
  ASM_SMT_TAC[ABC_DECODER_ORBIT_TRI; ABC_DECODER_AMBIENT_VARS]);;

let ABC_DECODER_CONSTRUCT_SUM_DELTA = prove
 (`!(r:A ring) (s:K->bool) x f.
        x IN s /\ (!u. u IN s ==> f u IN ring_carrier r)
        ==> ring_sum r s
              (\u. ring_mul r (if x = u then ring_1 r else ring_0 r) (f u)) =
            f x`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\u:K. if u = x then (f:K->A) x else ring_0 r)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let ABC_DECODER_CONSTRUCT_COLLAPSE = prove
 (`!(r:A ring) (amb:K->bool) ap (tp:K->A) M Ci b c.
        FINITE amb /\ ap SUBSET amb /\ b IN ap /\ c IN ap /\
        (!u. u IN amb ==> tp u = if b = u then ring_1 r else ring_0 r) /\
        (!u v. u IN amb /\ v IN amb ==> M u v IN ring_carrier r) /\
        (!u v. u IN ap /\ v IN ap ==> Ci u v IN ring_carrier r)
        ==> ring_sum r amb
              (\u. ring_mul r (tp u)
                     (ring_sum r amb
                        (\k. ring_mul r (M u k)
                               (RESTRICTION amb (\v. RESTRICTION ap
                                  (\d. if v IN ap then Ci v d else ring_0 r))
                                k c)))) =
            ring_sum r ap (\k. ring_mul r (M b k) (Ci k c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b:K) IN amb` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r amb
      (\u. ring_mul r (if b = u then ring_1 r else ring_0 r)
             (ring_sum r amb
                (\k. ring_mul r ((M:K->K->A) u k)
                       (RESTRICTION amb (\v. RESTRICTION ap
                          (\d. if v IN ap then (Ci:K->K->A) v d else ring_0 r))
                        k c))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_DECODER_CONSTRUCT_SUM_DELTA; RING_SUM] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r amb
      (\k. if k IN ap then ring_mul r ((M:K->K->A) b k) ((Ci:K->K->A) k c)
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM SET_TAC[]);;

let ABC_DECODER_ORBIT_EXISTS_FRAME_DATA = prove
 (`!p s point q a.
        abc_decoder_orbit p s point /\ &0 <= a /\ a <= &1
        ==> ?frame. abc_decoder_frame_data p s point q a frame`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_DECODER_ORBIT_IMP) THEN
  EXISTS_TAC
   `\g. rmatrix_mul (integer_mod_ring p) (abc_decoder_ambient p s q)
          (abc_decoder_ambient p s q) (abc_decoder_aperture p s q a)
          (abc_decoder_orbit_point_mat p s point q g)
          (RESTRICTION (abc_decoder_ambient p s q)
             (\v. RESTRICTION (abc_decoder_aperture p s q a)
                    (\b. if v IN abc_decoder_aperture p s q a
                         then rmatrix_inv (integer_mod_ring p)
                                (abc_decoder_aperture p s q a)
                                (abc_decoder_orbit_point_mat p s point q g) v b
                         else ring_0 (integer_mod_ring p))))` THEN
  ASM_SIMP_TAC[abc_decoder_frame_data; ABC_DECODER_APERTURE_NONEMPTY;
    RMATRIX_MUL] THEN
  SUBGOAL_THEN
   `FINITE(abc_decoder_ambient p s q) /\
    FINITE(abc_decoder_aperture p s q a) /\
    abc_decoder_aperture p s q a SUBSET abc_decoder_ambient p s q`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_ABC_DECODER_AMBIENT; FINITE_ABC_DECODER_APERTURE;
                 ABC_DECODER_APERTURE_EMBED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g (t:((num#num)#num->num)->bool).
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        t SUBSET abc_decoder_ambient p s q
        ==> rmatrix_mul (integer_mod_ring p) t t t
              (abc_decoder_orbit_point_mat p s point q g)
              (rmatrix_inv (integer_mod_ring p) t
                 (abc_decoder_orbit_point_mat p s point q g)) =
            rmatrix_1 (integer_mod_ring p) t`
  (LABEL_TAC "minv") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_MATRIX_BLOCK_UNITRIANGULAR_MUL_INV
       THEN
    EXISTS_TAC `\u v. --(abc_witt_weight (abc_decoder_carnot p) u) <
                      --(abc_witt_weight (abc_decoder_carnot p) v)` THEN
    REWRITE_TAC[TR_MATRIX_BLOCK_ORDER_REAL] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPEC_ALL ABC_DECODER_ORBIT_POINT_MAT_IN) THEN
      ASM_SMT_TAC[IN_RMATRIX];
      MATCH_MP_TAC ABC_DECODER_ORBIT_POINT_MAT_UNITRI THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g u v. u IN abc_decoder_ambient p s q /\ v IN abc_decoder_ambient p s q
            ==> abc_decoder_orbit_point_mat p s point q g u v IN
                ring_carrier(integer_mod_ring p)`
  (LABEL_TAC "mcar") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL ABC_DECODER_ORBIT_POINT_MAT_IN) THEN
    ASM_SMT_TAC[IN_RMATRIX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:num->num->int` THEN DISCH_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
    MAP_EVERY EXISTS_TAC [`integer_mod_ring p`; `abc_decoder_aperture p s q a`;
                          `abc_decoder_aperture p s q a`] THEN
    REWRITE_TAC[RMATRIX_MUL; RMATRIX_1] THEN
    MAP_EVERY X_GEN_TAC [`b:(num#num)#num->num`; `c:(num#num)#num->num`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_CONSTRUCT_COLLAPSE o
        lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ABC_DECODER_TEST_PROJ_APPLY; RMATRIX_INV; IN_RMATRIX];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "minv" (MP_TAC o SPECL [`g:num->num->int`;
                                     `abc_decoder_aperture p s q a`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `c:(num#num)#num->num` o
               C AP_THM `b:(num#num)#num->num`) THEN
    ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    ABBREV_TAC
     `L = RESTRICTION (abc_decoder_ambient p s q)
            (\v. RESTRICTION (abc_decoder_aperture p s q a)
                   (\b. if v IN abc_decoder_aperture p s q a
                        then rmatrix_inv (integer_mod_ring p)
                               (abc_decoder_aperture p s q a)
                               (abc_decoder_orbit_point_mat p s point q g) v b
                        else ring_0 (integer_mod_ring p)))` THEN
    ASM_CASES_TAC
     `P = rmatrix_mul (integer_mod_ring p) (abc_decoder_ambient p s q)
            (abc_decoder_ambient p s q) (abc_decoder_aperture p s q a)
            (abc_decoder_orbit_point_mat p s point q g)
            (L:((num#num)#num->num)->((num#num)#num->num)->int)` THENL
     [EXISTS_TAC `L:((num#num)#num->num)->((num#num)#num->num)->int` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "L" THEN REWRITE_TAC[RMATRIX_RESTRICTION] THEN
        ASM_SMT_TAC[RING_0; RMATRIX_INV; IN_RMATRIX];
        REPEAT GEN_TAC
            THEN
        STRIP_TAC THEN EXPAND_TAC "L" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `(v:(num#num)#num->num) IN abc_decoder_aperture p s q a`
            THEN
        REWRITE_TAC[abc_decoder_aperture; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    EXISTS_TAC
     `rmatrix_mul (integer_mod_ring p) (abc_decoder_ambient p s q)
        (abc_decoder_ambient p s q) (abc_decoder_aperture p s q a)
        (rmatrix_inv (integer_mod_ring p) (abc_decoder_ambient p s q)
           (abc_decoder_orbit_point_mat p s point q g))
        (P:((num#num)#num->num)->((num#num)#num->num)->int)` THEN
    ASM_REWRITE_TAC[RMATRIX_MUL] THEN
    ASM_SMT_TAC[RMATRIX_MUL_ASSOC; RMATRIX_INV; ABC_DECODER_ORBIT_POINT_MAT_IN;
      SUBSET_REFL; RMATRIX_MUL_LID]]);;
