(* ========================================================================= *)
(* Packet realization and interpolation from orbit data (paper, sections 6.2 *)
(* and 7.2): every orbit has, for 2 <= s, s^3 <= q and 0 < a <= 1/4, a frame *)
(* whose packet is strong (ABC_DECODER_FRAME_REALIZE). The frame comes from  *)
(* ABC/abc_decoder_packet_construct.ml, the two bounds                       *)
(* (ABC_DECODER_AMBIENT_DIM, ABC_DECODER_AMBIENT_POP) from                   *)
(* ABC/abc_decoder_count.ml, and the interpolation condition from            *)
(* ABC/abc_decoder_packet_line.ml with the packets of aperture a + sigma.    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - ABC_DECODER_FRAME_REALIZE is stated for the frames and packets of       *)
(*   ABC/abc_decoder_packet_frame.ml. No Witt ring is involved, so every     *)
(*   prime is allowed.                                                       *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_packet_frame.ml";;
needs "ABC/abc_decoder_count.ml";;
needs "ABC/abc_decoder_packet_line.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Transport of vectors along the monomial codes (a module homomorphism,     *)
(* injective on the ambient vectors) and linear combinations of columns in   *)
(* a submodule.                                                              *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_REALIZE_PUSH_HOM = prove
 (`!(r:A ring) (k:K->bool) (k':L->bool) (d:L->K).
        FINITE k' /\ (!x. x IN k' ==> d x IN k)
        ==> module_homomorphism r (free_module r k,free_module r k')
              (\y. RESTRICTION k' (\x. y (d x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_homomorphism; group_homomorphism;
    SUBSET; FORALL_IN_IMAGE; CONJUNCT2 FREE_MODULE; GSYM CONJ_ASSOC] THEN
  ASM_SMT_TAC[RESTRICTION_IN_FREE_MODULE; FREE_MODULE_COORDINATE;
    RESTRICTION_EXTENSION; RESTRICTION]);;

let ABC_DECODER_REALIZE_PUSH_INJ = prove
 (`!(r:A ring) (k:K->bool) (k':L->bool) (c:K->L) (d:L->K) y1 y2.
        FINITE k /\
        (!u. u IN k ==> c u IN k' /\ d (c u) = u) /\
        y1 IN group_carrier(FST(free_module r k)) /\
        y2 IN group_carrier(FST(free_module r k)) /\
        RESTRICTION k' (\x. y1 (d x)) = RESTRICTION k' (\x. y2 (d x))
        ==> y1 = y2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RVECTOR_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `k:K->bool`] THEN
  ASM_SIMP_TAC[GSYM RVECTOR_FREE_MODULE] THEN
  X_GEN_TAC `u:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `(c:K->L) u`) THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let ABC_DECODER_REALIZE_COMBINATION = prove
 (`!(r:A ring) (k:K->bool) (J:L->bool) Bm (col:L->K->A) (c:L->A).
        FINITE k /\ FINITE J /\ submodule r (free_module r k) Bm /\
        (!b. b IN J ==> RESTRICTION k (col b) IN Bm) /\
        (!b. b IN J ==> c b IN ring_carrier r) /\
        (!b u. b IN J /\ u IN k ==> col b u IN ring_carrier r)
        ==> RESTRICTION k (\u. ring_sum r J (\b. ring_mul r (col b u) (c b)))
            IN Bm`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION k
      (\u. ring_sum r J (\b. ring_mul r ((col:L->K->A) b u) (c b))) =
    RESTRICTION k
      (\u. ring_sum r J
             (\b. ring_mul r ((c:L->A) b) (RESTRICTION k (col b) u)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RESTRICTION_EXTENSION; RING_SUM_EQ; RESTRICTION; RING_MUL_SYM];
    ASM_SIMP_TAC[ABC_DECODER_CONSTRUCT_COMBINATION; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Packet realization. The packets of the interpolation condition are the    *)
(* transported packet spans of aperture a + sg.                              *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_FRAME_REALIZE = prove
 (`!p s point q a.
     abc_decoder_orbit p s point /\ 2 <= s /\ s EXP 3 <= q /\
     &0 < a /\ a <= &1 / &4
     ==> ?frame. abc_decoder_frame_data p s point q a frame /\
                 abc_decoder_packet_strong s p
                   (abc_decoder_frame_data_packet p s q a frame) a q`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_DECODER_ORBIT_IMP) THEN
  MP_TAC(SPEC_ALL ABC_DECODER_ORBIT_EXISTS_FRAME_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `frame:(num->num->int)->((num#num)#num->num)->((num#num)#num->num)->int`)
       THEN
  EXISTS_TAC
   `frame:(num->num->int)->((num#num)#num->num)->((num#num)#num->num)->int` THEN
  ASM_REWRITE_TAC[abc_decoder_packet_strong] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_DECODER_FRAME_DATA_PACKET_VALID];
    ALL_TAC] THEN
  REWRITE_TAC[abc_decoder_frame_data_packet; ABC_DECODER_PACKET_ACCESSORS]) THEN
  (SUBGOAL_THEN
   `CARD (IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s q)) =
    CARD (abc_decoder_ambient p s q) /\
    CARD (IMAGE (abc_decoder_mon_code s) (abc_decoder_aperture p s q a)) =
    CARD (abc_decoder_aperture p s q a)`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SIMP_TAC[FINITE_ABC_DECODER_AMBIENT; FINITE_ABC_DECODER_APERTURE] THEN
    MESON_TAC[ABC_DECODER_MON_CODE_INJ; ABC_DECODER_AMBIENT_VARS;
              ABC_DECODER_APERTURE_VARS];
    ALL_TAC]) THEN
  (REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_AMBIENT_DIM];
    MATCH_MP_TAC ABC_DECODER_AMBIENT_POP THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (X_GEN_TAC `sg:real` THEN STRIP_TAC THEN
  EXISTS_TAC
   `\g. IMAGE (\y:((num#num)#num->num)->int.
          RESTRICTION (IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s
              q))
            (\x. y (abc_decoder_mon_decode s x)))
        (abc_decoder_orbit_packet_span p s point q (a + sg) g)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!u. u IN abc_decoder_ambient p s q
        ==> abc_decoder_mon_code s u IN
            IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s q) /\
            abc_decoder_mon_decode s (abc_decoder_mon_code s u) = u`
  (LABEL_TAC "dc") THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE; ABC_DECODER_MON_DECODE_CODE;
     ABC_DECODER_AMBIENT_VARS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s q)
        ==> abc_decoder_mon_decode s x IN abc_decoder_ambient p s q`
  (LABEL_TAC "dV") THENL
   [ASM_SIMP_TAC[FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s q))`
  (LABEL_TAC "fV") THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_ABC_DECODER_AMBIENT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (integer_mod_ring p)
      (free_module (integer_mod_ring p) (abc_decoder_ambient p s q),
       free_module (integer_mod_ring p)
         (IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s q)))
      (\y:((num#num)#num->num)->int.
          RESTRICTION (IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s
              q))
            (\x. y (abc_decoder_mon_decode s x)))`
  (LABEL_TAC "hom") THENL
   [MATCH_MP_TAC ABC_DECODER_REALIZE_PUSH_HOM THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  REPEAT CONJ_TAC) THENL
  [(X_GEN_TAC `g:num->num->int` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `free_module (integer_mod_ring p) (abc_decoder_ambient p s q)` THEN
  ASM_REWRITE_TAC[ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE]);
   (REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `RESTRICTION (abc_decoder_ambient p s q)
      (\u. ring_sum (integer_mod_ring p) (abc_decoder_aperture p s q a)
             (\b. ring_mul (integer_mod_ring p)
                    ((frame:(num->num->int)->((num#num)#num->num)->
                            ((num#num)#num->num)->int) g u b)
                    (x (abc_decoder_mon_code s b))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rmatrix_apply; RESTRICTION_EXTENSION; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `u:(num#num)#num->num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_SMT_TAC[RING_SUM_IMAGE; ABC_DECODER_APERTURE_VARS; RING_SUM_EQ;
      ABC_DECODER_MON_DECODE_CODE; o_THM; FUN_IN_IMAGE];
    MATCH_MP_TAC ABC_DECODER_REALIZE_COMBINATION THEN
    ASM_SIMP_TAC[FINITE_ABC_DECODER_AMBIENT; FINITE_ABC_DECODER_APERTURE;
      ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `b:(num#num)#num->num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`p:num`; `s:num`;
        `point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int`;
        `q:num`; `a:real`; `a + sg:real`; `g:num->num->int`]
        ABC_DECODER_ORBIT_PACKET_SPAN_MONO) THEN
      ASM_SMT_TAC[ABC_DECODER_ORBIT_FRAME_COL_MEM];
      ASM_SMT_TAC[IN_RVECTOR; FUN_IN_IMAGE; abc_decoder_frame_data;
        IN_RMATRIX]]]);
   (X_GEN_TAC `g:num->num->int` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`;
    `free_module (integer_mod_ring p) (abc_decoder_ambient p s q)`;
    `free_module (integer_mod_ring p)
       (IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s q))`;
    `\y:((num#num)#num->num)->int.
       RESTRICTION (IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s q))
         (\x. y (abc_decoder_mon_decode s x))`;
    `abc_decoder_orbit_packet_span p s point q (a + sg) g`]
    MODULE_DIM_INJECTIVE_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_FREE_MODULE;
       ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE] THEN
    MAP_EVERY X_GEN_TAC [`y1:((num#num)#num->num)->int`;
                         `y2:((num#num)#num->num)->int`] THEN
    STRIP_TAC THEN MATCH_MP_TAC(ISPECL
     [`integer_mod_ring p`; `abc_decoder_ambient p s q`;
      `IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s q)`;
      `abc_decoder_mon_code s`; `abc_decoder_mon_decode s`]
          ABC_DECODER_REALIZE_PUSH_INJ) THEN
    ASM_SIMP_TAC[FINITE_ABC_DECODER_AMBIENT] THEN
    MP_TAC(MATCH_MP ABC_DECODER_CONSTRUCT_SUBMODULE_SUBSET
     (SPECL [`p:num`; `s:num`;
        `point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int`;
        `q:num`; `a + sg:real`; `g:num->num->int`]
        ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE)) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    REWRITE_TAC[module_dim] THEN DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD (abc_decoder_aperture p s q (a + sg)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_ORBIT_FINRANK_PACKET_SPAN_LE];
    MATCH_MP_TAC ABC_DECODER_APERTURE_GROW THEN ASM_REWRITE_TAC[]]);
   (MAP_EVERY X_GEN_TAC [`g:num->num->int`; `i:num`; `t:int`; `bb:idx`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?b0. bb = abc_decoder_mon_code s b0 /\ b0 IN abc_decoder_aperture p s q a`
  (X_CHOOSE_THEN `b0:(num#num)#num->num`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `s:num`;
    `point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int`;
    `q:num`; `a:real`; `sg:real`; `g:num->num->int`; `i:num`; `t:int`;
    `RESTRICTION (abc_decoder_ambient p s q)
       (\v. (frame:(num->num->int)->((num#num)#num->num)->
                   ((num#num)#num->num)->int)
              (group_mul(abc_decoder_g s integer_ring) g
                 (abc_decoder_simple integer_ring s i t)) v b0)`]
    ABC_DECODER_ORBIT_PACKET_SPAN_INTERPOLATE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_ORBIT_FRAME_COL_MEM; GROUP_MUL;
      ABC_DECODER_SIMPLE_IN; INTEGER_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:((num#num)#num->num)->(1->num)->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "w1") (CONJUNCTS_THEN2 (LABEL_TAC "w2")
      (CONJUNCTS_THEN2 (LABEL_TAC "w3") (LABEL_TAC "w4"))))) THEN
  EXISTS_TAC `\x:idx. w0 (abc_decoder_mon_decode s x):(1->num)->int` THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RESTRICTION; ABC_DECODER_MON_DECODE_CODE;
      ABC_DECODER_APERTURE_VARS];
    REPEAT GEN_TAC THEN ASM_SMT_TAC[IN_IMAGE; RESTRICTION_EXTENSION;
      RESTRICTION]])]);;
