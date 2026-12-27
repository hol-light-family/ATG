(* ========================================================================= *)
(* Interface between an orbit and the decoder (paper, sections 6.2, 7.2). A  *)
(* frame picks, for each mask g, a section of the common projection          *)
(* abc_decoder_test_proj (the test coordinates of the aperture inside the    *)
(* ambient monomials). Its defining property, the lifting property, writes   *)
(* every input as a combination of the translated coefficient functionals    *)
(* (the columns of abc_decoder_orbit_point_mat at g); for the section itself *)
(* only coefficients in the aperture are used.                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Orbits as in ABC/abc_decoder_orbit.ml (an orbit is a function point     *)
(*   with abc_decoder_orbit p s point); slots, the ambient set and the       *)
(*   aperture as in ABC/abc_decoder_slot_defs.ml; matrices as in             *)
(*   ABC/abc_decoder_decode.ml over integer_mod_ring p, indexed by the sets  *)
(*   abc_decoder_ambient p s q and abc_decoder_aperture p s q a of exponent  *)
(*   vectors.                                                                *)
(* - The matrix of the translated coefficient functionals is                 *)
(*   abc_decoder_orbit_point_mat p s point q g; the common projection is     *)
(*   abc_decoder_test_proj p s q a, with the entries of                      *)
(*   ABC_DECODER_TEST_PROJ_APPLY.                                            *)
(* - Frames are given by the predicate abc_decoder_frame_data p s point q a  *)
(*   frame, frame : (num->num->int) -> monomial -> monomial -> int; the      *)
(*   conjuncts are: the aperture is not empty; the typing of frame g (a      *)
(*   matrix in rmatrix); abc_decoder_test_proj p s q a times frame g is the  *)
(*   identity matrix; the lifting property; the last three for g in the      *)
(*   group abc_decoder_g s integer_ring. In the lifting property the input P *)
(*   and the coefficients Q are matrices of rmatrix (integer_mod_ring p)     *)
(*   over the ambient and aperture sets.                                     *)
(* - The packet of a frame is abc_decoder_frame_data_packet p s q a frame.   *)
(*   Packet coordinates are subsets of idx (ABC/abc_decoder_packet.ml), so   *)
(*   exponent vectors are coded by abc_decoder_mon_code s m = ixfun (slots)  *)
(*   (Ixn o m) (injective on vectors supported in the slots, inverse         *)
(*   abc_decoder_mon_decode s): abc_decoder_packet_v and                     *)
(*   abc_decoder_packet_b are the images of the ambient set and the          *)
(*   aperture, abc_decoder_packet_pi and abc_decoder_packet_f at g the       *)
(*   matrices abc_decoder_test_proj p s q a and frame g read through the     *)
(*   codes. Validity of the packet is ABC_DECODER_FRAME_DATA_PACKET_VALID.   *)
(* - The existence of a frame whose packet is strong (for every orbit;       *)
(*   abc_decoder_orbit includes prime p and ~(s = 0)) is the theorem         *)
(*   ABC_DECODER_FRAME_REALIZE of ABC/abc_decoder_packet_realize.ml.         *)
(* Priority: real (weights and bounds).                                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_orbit.ml";;
needs "ABC/abc_decoder_slot.ml";;
needs "ABC/abc_decoder_packet_strong.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Translated coefficient functionals and the test projection.               *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_orbit_point_mat = new_definition
 `abc_decoder_orbit_point_mat (p:num) (s:num)
    (point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int)
    (q:num) (g:num->num->int) =
   RESTRICTION (abc_decoder_ambient p s q) (\u.
     RESTRICTION (abc_decoder_ambient p s q) (\v.
       poly_extend (integer_mod_ring p,
                    poly_ring (integer_mod_ring p) (:(num#num)#num))
         (poly_const (integer_mod_ring p)) (point g)
         (tr_mv_polynomial_monomial (integer_mod_ring p) u
            (ring_1 (integer_mod_ring p))) v))`;;

let abc_decoder_test_proj = new_definition
 `abc_decoder_test_proj (p:num) (s:num) (q:num) (a:real) =
   RESTRICTION (abc_decoder_aperture p s q a) (\b.
     RESTRICTION (abc_decoder_ambient p s q) (\v:(num#num)#num->num.
       if b = v then ring_1 (integer_mod_ring p)
       else ring_0 (integer_mod_ring p)))`;;

let ABC_DECODER_TEST_PROJ_APPLY = prove
 (`!p s q a b v.
        a <= &1 /\ b IN abc_decoder_aperture p s q a /\
        v IN abc_decoder_ambient p s q
        ==> abc_decoder_test_proj p s q a b v =
            if b = v then ring_1 (integer_mod_ring p)
            else ring_0 (integer_mod_ring p)`,
  SIMP_TAC[abc_decoder_test_proj; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Frames.                                                                   *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_frame_data = new_definition
 `abc_decoder_frame_data (p:num) (s:num)
    (point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int)
    (q:num) (a:real)
    (frame:(num->num->int)->((num#num)#num->num)->((num#num)#num->num)->int)
    <=>
   ~(abc_decoder_aperture p s q a = {}) /\
   (!g. g IN group_carrier(abc_decoder_g s integer_ring)
        ==> frame g IN rmatrix (integer_mod_ring p)
                         (abc_decoder_ambient p s q)
                         (abc_decoder_aperture p s q a)) /\
   (!g. g IN group_carrier(abc_decoder_g s integer_ring)
        ==> rmatrix_mul (integer_mod_ring p) (abc_decoder_aperture p s q a)
              (abc_decoder_ambient p s q) (abc_decoder_aperture p s q a)
              (abc_decoder_test_proj p s q a) (frame g) =
            rmatrix_1 (integer_mod_ring p) (abc_decoder_aperture p s q a)) /\
   (!g P. g IN group_carrier(abc_decoder_g s integer_ring) /\
          P IN rmatrix (integer_mod_ring p) (abc_decoder_ambient p s q)
                       (abc_decoder_aperture p s q a)
          ==> ?Q. Q IN rmatrix (integer_mod_ring p)
                         (abc_decoder_ambient p s q)
                         (abc_decoder_aperture p s q a) /\
                  P = rmatrix_mul (integer_mod_ring p)
                        (abc_decoder_ambient p s q)
                        (abc_decoder_ambient p s q)
                        (abc_decoder_aperture p s q a)
                        (abc_decoder_orbit_point_mat p s point q g) Q /\
                  (P = frame g
                   ==> !v b. v IN abc_decoder_ambient p s q /\
                             b IN abc_decoder_aperture p s q a /\
                             a * &q * &p pow (s - 1) <
                             abc_witt_weight (abc_decoder_small_wt p) v
                             ==> Q v b = ring_0 (integer_mod_ring p)))`;;

(* ------------------------------------------------------------------------- *)
(* The packet of a frame.                                                    *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_mon_code = new_definition
 `abc_decoder_mon_code (s:num) (m:(num#num)#num->num) =
        ixfun (abc_decoder_slot s) (\v. Ixn (m v))`;;

let abc_decoder_mon_decode = new_definition
 `abc_decoder_mon_decode (s:num) (x:idx) =
        \v:(num#num)#num. if v IN abc_decoder_slot s
                          then (@n. ixapp (abc_decoder_slot s) x v = Ixn n)
                          else 0`;;

let ABC_DECODER_MON_DECODE_CODE = prove
 (`!s m. monomial_vars m SUBSET abc_decoder_slot s
         ==> abc_decoder_mon_decode s (abc_decoder_mon_code s m) = m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_decoder_mon_decode; abc_decoder_mon_code; FUN_EQ_THM] THEN
  X_GEN_TAC `v:(num#num)#num` THEN COND_CASES_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_ABC_DECODER_SLOT];
    UNDISCH_TAC `monomial_vars m SUBSET abc_decoder_slot s` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

let abc_decoder_frame_data_packet = new_definition
 `abc_decoder_frame_data_packet (p:num) (s:num) (q:num) (a:real)
    (frame:(num->num->int)->((num#num)#num->num)->((num#num)#num->num)->int) =
   (IMAGE (abc_decoder_mon_code s) (abc_decoder_ambient p s q),
    IMAGE (abc_decoder_mon_code s) (abc_decoder_aperture p s q a),
    RESTRICTION (IMAGE (abc_decoder_mon_code s) (abc_decoder_aperture p s q a))
      (\x. RESTRICTION (IMAGE (abc_decoder_mon_code s)
                              (abc_decoder_ambient p s q))
         (\y. abc_decoder_test_proj p s q a (abc_decoder_mon_decode s x)
                                    (abc_decoder_mon_decode s y))),
    (\g. RESTRICTION (IMAGE (abc_decoder_mon_code s)
                            (abc_decoder_ambient p s q))
           (\x. RESTRICTION (IMAGE (abc_decoder_mon_code s)
                                   (abc_decoder_aperture p s q a))
              (\y. frame g (abc_decoder_mon_decode s x)
                           (abc_decoder_mon_decode s y)))))`;;

let ABC_DECODER_MON_CODE_INJ = prove
 (`!s m m'. monomial_vars m SUBSET abc_decoder_slot s /\
            monomial_vars m' SUBSET abc_decoder_slot s /\
            abc_decoder_mon_code s m = abc_decoder_mon_code s m'
            ==> m = m'`,
  MESON_TAC[ABC_DECODER_MON_DECODE_CODE]);;

let ABC_DECODER_AMBIENT_VARS = prove
 (`!p s q m. m IN abc_decoder_ambient p s q
             ==> monomial_vars m SUBSET abc_decoder_slot s`,
  SIMP_TAC[abc_decoder_ambient; IN_ELIM_THM]);;

let ABC_DECODER_APERTURE_VARS = prove
 (`!p s q a m. m IN abc_decoder_aperture p s q a
               ==> monomial_vars m SUBSET abc_decoder_slot s`,
  SIMP_TAC[abc_decoder_aperture; IN_ELIM_THM]);;

let ABC_DECODER_FRAME_DATA_PACKET_VALID = prove
 (`!p s point q a frame.
        abc_decoder_orbit p s point /\
        abc_decoder_frame_data p s point q a frame
        ==> abc_decoder_packet p (group_carrier(abc_decoder_g s integer_ring))
              (abc_decoder_frame_data_packet p s q a frame)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_DECODER_ORBIT_IMP) THEN
  UNDISCH_TAC `abc_decoder_frame_data p s point q a frame` THEN
  REWRITE_TAC[abc_decoder_frame_data] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fr")
    (CONJUNCTS_THEN2 (LABEL_TAC "li") (LABEL_TAC "lift")))) THEN
  ASM_SIMP_TAC[abc_decoder_packet; abc_decoder_frame_data_packet;
    ABC_DECODER_PACKET_ACCESSORS; FINITE_IMAGE; FINITE_ABC_DECODER_AMBIENT;
    FINITE_ABC_DECODER_APERTURE; IMAGE_EQ_EMPTY; ABC_DECODER_AMBIENT_NONEMPTY;
    RMATRIX_RESTRICTION; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
    ABC_DECODER_MON_DECODE_CODE; ABC_DECODER_AMBIENT_VARS;
    ABC_DECODER_APERTURE_VARS] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[abc_decoder_test_proj; RESTRICTION]
       THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ASM_SMT_TAC[IN_RMATRIX];
    ALL_TAC] THEN
  X_GEN_TAC `g:num->num->int` THEN DISCH_TAC THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`integer_mod_ring p`;
    `IMAGE (abc_decoder_mon_code s) (abc_decoder_aperture p s q a)`;
    `IMAGE (abc_decoder_mon_code s) (abc_decoder_aperture p s q a)`] THEN
  REWRITE_TAC[RMATRIX_MUL; RMATRIX_1; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_IMAGE] THEN
  X_GEN_TAC `b:(num#num)#num->num` THEN DISCH_TAC THEN
  X_GEN_TAC `c:(num#num)#num->num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT; FUN_IN_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [MESON_TAC[ABC_DECODER_MON_CODE_INJ; ABC_DECODER_AMBIENT_VARS]; DISCH_THEN
       SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(abc_decoder_mon_code s b = abc_decoder_mon_code s c) <=> b = c`
  SUBST1_TAC THENL [ASM_SMT_TAC[ABC_DECODER_MON_CODE_INJ;
      ABC_DECODER_APERTURE_VARS]; ALL_TAC] THEN
  USE_THEN "li" (MP_TAC o SPEC `g:num->num->int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `c:(num#num)#num->num` o
             C AP_THM `b:(num#num)#num->num`) THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[o_THM; RESTRICTION; FUN_IN_IMAGE;
    ABC_DECODER_MON_DECODE_CODE; ABC_DECODER_AMBIENT_VARS;
    ABC_DECODER_APERTURE_VARS]);;
