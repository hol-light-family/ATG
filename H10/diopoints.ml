(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the points that represent the integers    *)
(* form a Diophantine set over Q, and so does the graph of their addition.   *)
(*                                                                           *)
(* The integer n is represented by the point h10_pt n of E(F), F = Q(sqrt 2) *)
(* (H10/defs.ml). Here a point of E(F) becomes a tuple of five rationals     *)
(* indexed by the type h10coord: a flag and the coordinates of x and of y in *)
(* the basis 1, sqrt 2, the point at infinity being the tuple of zeros       *)
(* (h10_code); h10_enc n is the tuple of h10_pt n. The proofs work with the  *)
(* points over L = Q(sqrt 2, i), coded by triples (flag,x,y) of elements of  *)
(* L (ec_code, Elliptic/eccode.ml); h10_ltuple maps the tuple of a point to  *)
(* the code of its lift to L (H10_LTUPLE_CODE). The sets below are sets of   *)
(* tuples a of rationals given by conditions on codes c(a) that depend       *)
(* polynomially on a (sqrt2i_codefun, H10/diocalc.ml), and they are          *)
(* Diophantine over Q.                                                       *)
(*                                                                           *)
(* - The encoding: the index type is finite (H10COORD_FINITE), h10_enc is    *)
(*   injective with rational values (H10_ENC_INJ, H10_ENC_RATIONAL,          *)
(*   H10_ENC_CLAUSES), and a tuple is determined by its code                 *)
(*   (H10_LTUPLE_INJ).                                                       *)
(* - The lift of E(F) into E(L): the lift of Q lies on the curve over L      *)
(*   exactly when Q lies on E (H10_LIFT_CURVE_EQ), and the lift commutes     *)
(*   with multiples (H10_LIFT_POW).                                          *)
(* - The group law. For every Weierstrass equation over L the graph of the   *)
(*   addition of points, read on codes, is Diophantine over Q                *)
(*   (SQRT2I_EC_ADD_DIOPHANTINE): by the case formula EC_ADD_CODE_CASES it   *)
(*   is given by polynomial equations in the three codes, the slope and one  *)
(*   inverse. For E over L this is H10_LADD_DIOPHANTINE. From it: the        *)
(*   relation "c3 is the code of sigma(P - U)" behind the test values        *)
(*   (H10_LSUB_DIOPHANTINE; negation and sigma are substitutions in the      *)
(*   codes), and the multiple [k]P for every fixed k (H10_LMUL_DIOPHANTINE,  *)
(*   by induction on k).                                                     *)
(* - The codes of the points of Gamma (H10_GAMMA_CODE_DIOPHANTINE): Gamma    *)
(*   consists of the multiples [k]R of the points R of E(F), for one k, and  *)
(*   a point of E(L) whose code comes from a tuple is the lift of a point of *)
(*   E(F). The codes of the auxiliary points [a]P0 + iota([b]P0)             *)
(*   (H10_AUX_CODE_DIOPHANTINE): iota is a substitution in the codes.        *)
(* - Hence the tuples h10_enc n form a Diophantine set over Q                *)
(*   (H10_GAMMA_DIOPHANTINE), and the graph of addition on them is           *)
(*   Diophantine over Q (H10_ADD_DIOPHANTINE): two of the properties of a    *)
(*   Diophantine model of the integers (Elliptic/diomodel.ml).               *)
(*                                                                           *)
(* Sources: M. Bhargava and A. Burungale, "A Diophantine definition of Z in  *)
(* Q", sections 4 and 5; G. Cornelissen and K. Zahidi, "Topology of          *)
(* Diophantine sets: remarks on Mazur's conjectures" (Diophantine models).   *)
(* ========================================================================= *)

needs "Elliptic/eccode.ml";;
needs "H10/lcurve.ml";;
needs "H10/defs.ml";;
needs "H10/model.ml";;
needs "H10/diocalc.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The five coordinates of a tuple that stands for a point of E(F), the      *)
(* tuple of a point, the tuple of the integer n, and the code over L of the  *)
(* point that a tuple stands for.                                            *)
(* ------------------------------------------------------------------------- *)

let h10coord_INDUCT,h10coord_RECURSION = define_type
 "h10coord = H10_V | H10_X0 | H10_X1 | H10_Y0 | H10_Y1";;

let h10_coord = define
 `(h10_coord H10_V (p:(real#real)#(real#real)) = &1) /\
  (h10_coord H10_X0 p = FST(FST p)) /\
  (h10_coord H10_X1 p = SND(FST p)) /\
  (h10_coord H10_Y0 p = FST(SND p)) /\
  (h10_coord H10_Y1 p = SND(SND p))`;;

let h10_code = define
 `(h10_code (NONE:((real#real)#(real#real))option) =
        (\k:h10coord. &0)) /\
  (h10_code (SOME p) = (\k. h10_coord k p))`;;

let h10_enc = new_definition
 `h10_enc (n:int) = h10_code (h10_pt n)`;;

let h10_ltuple = new_definition
 `h10_ltuple (c:h10coord->real) =
        (((c H10_V,&0),(&0,&0)),
         ((c H10_X0,c H10_X1),(&0,&0)),
         ((c H10_Y0,c H10_Y1),(&0,&0)))`;;

(* ------------------------------------------------------------------------- *)
(* The index type is finite; the tuple of a point determines the point, and  *)
(* for a point of E(F) its coordinates are rational.                         *)
(* ------------------------------------------------------------------------- *)

let H10COORD_FORALL = prove
 (`!P. (!k:h10coord. P k) <=>
       P H10_V /\ P H10_X0 /\ P H10_X1 /\ P H10_Y0 /\ P H10_Y1`,
  GEN_TAC THEN EQ_TAC THENL
   [SIMP_TAC[]; MATCH_ACCEPT_TAC h10coord_INDUCT]);;

let H10COORD_FINITE = prove
 (`FINITE(:h10coord)`,
  SUBGOAL_THEN `(:h10coord) = {H10_V,H10_X0,H10_X1,H10_Y0,H10_Y1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
    MATCH_MP_TAC h10coord_INDUCT THEN REWRITE_TAC[];
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]]);;

let HDP_CODE_INJ = prove
 (`!P Q. h10_code P = h10_code Q <=> P = Q`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; h10_code; FUN_EQ_THM;
              H10COORD_FORALL; h10_coord; option_DISTINCT; option_INJ;
              PAIR_EQ; REAL_OF_NUM_EQ; ARITH_EQ; GSYM CONJ_ASSOC]);;

let HDP_CODE_X = prove
 (`!Q. h10_code Q H10_V = (if Q = NONE then &0 else &1) /\
       h10_code Q H10_X0 = h10_x0 Q /\ h10_code Q H10_X1 = h10_x1 Q`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; h10_code; h10_coord;
              h10_x0; h10_x1; option_DISTINCT]);;

let HDP_CODE_RATIONAL = prove
 (`!Q k. ec_curve h10q_curve Q ==> rational(h10_code Q k)`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; h10_code; h10q_curve;
    ec_curve; SQRT2_FIELD_CLAUSES; RATIONAL_NUM; H10COORD_FORALL; h10_coord]);;

(* ------------------------------------------------------------------------- *)
(* From a tuple to the code over L: for the tuple of a point Q of E(F) it is *)
(* the code of the lift of Q, and the tuple is determined by it.             *)
(* ------------------------------------------------------------------------- *)

let H10_LTUPLE_CODE = prove
 (`!Q. h10_ltuple(h10_code Q) = ec_code sqrt2i_field (h10_lift Q)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; h10_lift; ec_map; ec_code;
              h10_ltuple; h10_code; h10_coord; SQRT2I_FIELD_CLAUSES]);;

let H10_LTUPLE_INJ = prove
 (`!c d. h10_ltuple c = h10_ltuple d <=> c = d`,
  REWRITE_TAC[h10_ltuple; PAIR_EQ; FUN_EQ_THM; H10COORD_FORALL;
              GSYM CONJ_ASSOC]);;

let H10_LTUPLE_CODEFUN = prove
 (`!(h:h10coord->V). sqrt2i_codefun (\a:V->real. h10_ltuple (\k. a(h k)))`,
  ASM_SIMP_TAC[sqrt2i_codefun; sqrt2i_polyfun; h10_ltuple; RING_POLYFUN_VAR;
    RING_POLYFUN_CONST; IN_RATIONAL_FIELD; RATIONAL_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The tuples of the integers.                                               *)
(* ------------------------------------------------------------------------- *)

let H10_ENC_INJ = prove
 (`!m n. h10_enc m = h10_enc n <=> m = n`,
  REWRITE_TAC[h10_enc; HDP_CODE_INJ; H10_PT_CLAUSES]);;

let H10_ENC_RATIONAL = prove
 (`!n k. rational(h10_enc n k)`,
  SIMP_TAC[h10_enc; HDP_CODE_RATIONAL; H10_PT_CLAUSES]);;

let H10_ENC_CLAUSES = prove
 (`h10_enc(&0) = (\k:h10coord. &0) /\
   (!n. h10_enc n H10_V = (if n = &0 then &0 else &1)) /\
   (!n. h10_enc n H10_X0 = h10_x0(h10_pt n)) /\
   (!n. h10_enc n H10_X1 = h10_x1(h10_pt n)) /\
   (!n x0 x1 y0 y1.
        h10_pt n = SOME((x0,x1),(y0,y1))
        ==> h10_enc n H10_V = &1 /\
            h10_enc n H10_X0 = x0 /\ h10_enc n H10_X1 = x1 /\
            h10_enc n H10_Y0 = y0 /\ h10_enc n H10_Y1 = y1)`,
  ASM_SIMP_TAC[h10_enc; h10_code; h10_coord; HDP_CODE_X; H10_PT_CLAUSES]);;

let H10_LTUPLE_ENC = prove
 (`!n. h10_ltuple(h10_enc n) = ec_code sqrt2i_field (h10_lift(h10_pt n))`,
  REWRITE_TAC[h10_enc; H10_LTUPLE_CODE]);;

let H10_LTUPLE_ENC_INJ = prove
 (`!m n. h10_ltuple(h10_enc m) = h10_ltuple(h10_enc n) <=> m = n`,
  REWRITE_TAC[H10_LTUPLE_INJ; H10_ENC_INJ]);;

let H10_LTUPLE_ENC_CODEFUN = prove
 (`!n. sqrt2i_codefun (\a:V->real. h10_ltuple(h10_enc n))`,
  ASM_SIMP_TAC[sqrt2i_codefun; sqrt2i_polyfun; h10_ltuple; RING_POLYFUN_CONST;
    IN_RATIONAL_FIELD; RATIONAL_NUM; H10_ENC_RATIONAL]);;

(* ------------------------------------------------------------------------- *)
(* The lift from E(F) to E(L): the lift of Q lies on the curve over L        *)
(* exactly when Q lies on E, and the lift commutes with multiples.           *)
(* ------------------------------------------------------------------------- *)

let H10_LIFT_CURVE_EQ = prove
 (`!Q. ec_curve h10q_lcurve (h10_lift Q) <=> ec_curve h10q_curve Q`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; h10_lift; ec_map;
              h10q_lcurve; h10q_curve; ec_curve; SWG_RING_POW_23;
              SQRT2I_FIELD_CLAUSES; SQRT2_FIELD_CLAUSES; PAIR_EQ;
              RATIONAL_NUM] THEN
  REPEAT GEN_TAC THEN
  REPEAT(MATCH_MP_TAC(TAUT `(q <=> q') ==> (p /\ q <=> p /\ q')`)) THEN
  REAL_ARITH_TAC);;

let H10_LIFT_POW = prove
 (`!Q k. ec_curve h10q_curve Q
         ==> group_pow (ec_group h10q_lcurve) (h10_lift Q) k =
             h10_lift(group_pow (ec_group h10q_curve) Q k)`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; GROUP_MONOMORPHISM_IMP_HOMOMORPHISM;
    H10_LIFT; H10Q_CURVE_GROUP; IN]);;

(* ------------------------------------------------------------------------- *)
(* The curve E over L: its coefficients, and what is used of its group.      *)
(* ------------------------------------------------------------------------- *)

let HDP_LCURVE = prove
 (`h10q_lcurve =
   (sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,
    ((-- &11243,&7950),(&0,&0)),ring_0 sqrt2i_field) /\
   ((-- &11243,&7950),(&0,&0)) IN ring_carrier sqrt2i_field`,
  REWRITE_TAC[h10q_lcurve; SQRT2I_FIELD_CLAUSES; RATIONAL_NUM;
              RATIONAL_NEG_EQ]);;

let HDP_LCURVE_GROUP = prove
 (`ec_curve h10q_lcurve NONE /\
   (!P. ec_curve h10q_lcurve P
        ==> ec_curve h10q_lcurve (ec_neg h10q_lcurve P)) /\
   (!P Q. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve Q
          ==> ec_curve h10q_lcurve (ec_add h10q_lcurve P Q)) /\
   (!P k. ec_curve h10q_lcurve P
          ==> ec_curve h10q_lcurve
                (group_pow (ec_group h10q_lcurve) P k)) /\
   (!P. ec_curve h10q_lcurve P
        ==> ec_neg h10q_lcurve (ec_neg h10q_lcurve P) = P) /\
   (!P. ec_add h10q_lcurve P NONE = P) /\
   (!P. group_pow (ec_group h10q_lcurve) P 0 = NONE) /\
   (!P k. group_pow (ec_group h10q_lcurve) P (SUC k) =
          ec_add h10q_lcurve P (group_pow (ec_group h10q_lcurve) P k))`,
  MP_TAC(ISPEC `ec_group h10q_lcurve` GROUP_INV) THEN
  MP_TAC(ISPEC `ec_group h10q_lcurve` GROUP_INV_INV) THEN
  MP_TAC(ISPEC `ec_group h10q_lcurve` GROUP_MUL) THEN
  MP_TAC(ISPEC `ec_group h10q_lcurve` GROUP_POW) THEN
  SIMP_TAC[group_pow; H10Q_LCURVE_GROUP; IN; h10q_lcurve; ec_curve; ec_add]);;

(* ------------------------------------------------------------------------- *)
(* Codes of points of E: they lie in L^3 and determine the point.            *)
(* ------------------------------------------------------------------------- *)

let HDP_CODE_CARRIER = prove
 (`!P. ec_curve h10q_lcurve P
       ==> ec_code sqrt2i_field P IN
           ring_carrier sqrt2i_field CROSS ring_carrier sqrt2i_field CROSS
           ring_carrier sqrt2i_field`,
  ASM_SMT_TAC[h10q_lcurve; EC_CODE_CARRIER]);;

let HDP_CODE_EQ = prove
 (`!P Q. ec_code sqrt2i_field P = ec_code sqrt2i_field Q <=> P = Q`,
  ASM_SIMP_TAC[EC_CODE_EQ; SQRT2I_FIELD_NUMBER_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Negation, the automorphism iota and the conjugation sigma on codes: each  *)
(* is a substitution in the coordinates (on E the negative of (x,y) is       *)
(* (x,-y) since a1 = a3 = 0).                                                *)
(* ------------------------------------------------------------------------- *)

let HDP_CODE_NEG = prove
 (`!U. ec_curve h10q_lcurve U
       ==> ec_code sqrt2i_field (ec_neg h10q_lcurve U) =
           (FST(ec_code sqrt2i_field U),
            FST(SND(ec_code sqrt2i_field U)),
            ring_neg sqrt2i_field (SND(SND(ec_code sqrt2i_field U))))`,
  ASM_SIMP_TAC[HDP_LCURVE; FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve;
    ec_neg; ec_code; RING_NEG_0; RING_MUL_LZERO; RING_ADD_RZERO; RING_0]);;

let HDP_CODE_IOTA = prove
 (`!U. ec_curve h10q_lcurve U
       ==> ec_code sqrt2i_field (ec_cov_point sqrt2i_field h10q_liota U) =
           (FST(ec_code sqrt2i_field U),
            ring_neg sqrt2i_field (FST(SND(ec_code sqrt2i_field U))),
            ring_mul sqrt2i_field ((&0,&0),(&1,&0))
                     (SND(SND(ec_code sqrt2i_field U))))`,
  ASM_SIMP_TAC[HDP_LCURVE; FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve;
    H10Q_LCURVE_IOTA; ec_code; RING_NEG_0; RING_MUL_RZERO; SQRT2I_I]);;

let HDP_CODE_SIGMA = prove
 (`!U. ec_code sqrt2i_field (ec_map sqrt2i_sigma U) =
       (FST(ec_code sqrt2i_field U),
        sqrt2i_sigma(FST(SND(ec_code sqrt2i_field U))),
        sqrt2i_sigma(SND(SND(ec_code sqrt2i_field U))))`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_code;
    SQRT2I_FIELD_CLAUSES; SQRT2I_SIGMA]);;

let HDP_NEG_NEG = prove
 (`!y. ring_neg sqrt2i_field (ring_neg sqrt2i_field y) = y`,
  REWRITE_TAC[FORALL_PAIR_THM; SQRT2I_FIELD_CLAUSES; REAL_NEG_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The relation "c3 is the code of sigma(P - U)" between the codes of P, U   *)
(* and a third code is the graph of addition at substituted codes.           *)
(* ------------------------------------------------------------------------- *)

let HDP_LSUB_CODES = prove
 (`!c1 c2 c3.
     (?P U. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve U /\
            c1 = ec_code sqrt2i_field P /\ c2 = ec_code sqrt2i_field U /\
            c3 = ec_code sqrt2i_field
                   (ec_map sqrt2i_sigma
                     (ec_add h10q_lcurve P (ec_neg h10q_lcurve U)))) <=>
     (?P Q. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve Q /\
            c1 = ec_code sqrt2i_field P /\
            (FST c2,FST(SND c2),ring_neg sqrt2i_field (SND(SND c2))) =
            ec_code sqrt2i_field Q /\
            (FST c3,sqrt2i_sigma(FST(SND c3)),sqrt2i_sigma(SND(SND c3))) =
            ec_code sqrt2i_field (ec_add h10q_lcurve P Q))`,
  ASM_SMT_TAC[HDP_LCURVE_GROUP; HDP_CODE_NEG; HDP_CODE_SIGMA; SQRT2I_SIGMA;
    HDP_NEG_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The multiples: [0]P = O, and [k + 1]P = P + [k]P through the code of      *)
(* [k]P and two instances of the graph of addition.                          *)
(* ------------------------------------------------------------------------- *)

let HDP_LMUL_CODES = prove
 (`(!c1 c2.
      (?P. ec_curve h10q_lcurve P /\ c1 = ec_code sqrt2i_field P /\
           c2 = ec_code sqrt2i_field
                  (group_pow (ec_group h10q_lcurve) P 0)) <=>
      (?P Q. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve Q /\
             c1 = ec_code sqrt2i_field P /\ c2 = ec_code sqrt2i_field Q /\
             c1 = ec_code sqrt2i_field (ec_add h10q_lcurve P Q)) /\
      c2 = ec_code sqrt2i_field NONE) /\
   (!k c1 c2.
      (?P. ec_curve h10q_lcurve P /\ c1 = ec_code sqrt2i_field P /\
           c2 = ec_code sqrt2i_field
                  (group_pow (ec_group h10q_lcurve) P (SUC k))) <=>
      (?d. d IN ring_carrier sqrt2i_field CROSS ring_carrier sqrt2i_field
                CROSS ring_carrier sqrt2i_field /\
           (?P. ec_curve h10q_lcurve P /\ c1 = ec_code sqrt2i_field P /\
                d = ec_code sqrt2i_field
                     (group_pow (ec_group h10q_lcurve) P k)) /\
           (?P Q. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve Q /\
                  c1 = ec_code sqrt2i_field P /\
                  d = ec_code sqrt2i_field Q /\
                  c2 = ec_code sqrt2i_field (ec_add h10q_lcurve P Q))))`,
  REWRITE_TAC[HDP_LCURVE_GROUP] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  EQ_TAC THEN ASM_SMT_TAC[HDP_LCURVE_GROUP; HDP_CODE_CARRIER; HDP_CODE_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The group Gamma on codes. A point of E whose code comes from a tuple is   *)
(* the lift of a point R of E(F), and Gamma consists of the multiples [k]R   *)
(* of the points R of E(F), for one fixed k.                                 *)
(* ------------------------------------------------------------------------- *)

let HDP_LTUPLE_LIFT = prove
 (`!b P. h10_ltuple b = ec_code sqrt2i_field P ==> ?R. P = h10_lift R`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; h10_ltuple; ec_code;
              PAIR_EQ] THEN
  CONJ_TAC THEN ASM_SMT_TAC[h10_lift; ec_map]);;

let HDP_GAMMA_CODES = prove
 (`?k. !c. (?n. c = h10_ltuple(h10_enc n)) <=>
           (?b. (!j. rational(b j)) /\
                ?P. ec_curve h10q_lcurve P /\
                    h10_ltuple b = ec_code sqrt2i_field P /\
                    c = ec_code sqrt2i_field
                          (group_pow (ec_group h10q_lcurve) P k))`,
  X_CHOOSE_THEN `m:num` (ASSUME_TAC o CONJUNCT2) H10_PT_GAMMA THEN
  EXISTS_TAC `2 * m` THEN GEN_TAC THEN REWRITE_TAC[H10_LTUPLE_ENC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h10_pt n`) THEN
    ASM_SMT_TAC[HDP_CODE_RATIONAL; H10_LIFT_CURVE_EQ; H10_LTUPLE_CODE;
      H10_LIFT_POW];
    ASM_SMT_TAC[HDP_LTUPLE_LIFT; H10_LIFT_CURVE_EQ; H10_LIFT_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary points on codes: h10_aux(a,b) = [a]P0 + iota([b]P0) is the  *)
(* sum of a point of Gamma and of iota of a point of Gamma.                  *)
(* ------------------------------------------------------------------------- *)

let HDP_AUX_CURVE = prove
 (`(!n. ec_curve h10q_lcurve (h10_lift(h10_pt n))) /\
   (!n. ec_curve h10q_lcurve
          (ec_cov_point sqrt2i_field h10q_liota (h10_lift(h10_pt n))))`,
  REWRITE_TAC[el 1 (CONJUNCTS H10_AUX_PT);
    H10_AUX_CURVE]);;

let HDP_AUX_CODES = prove
 (`!c. (?g. c = ec_code sqrt2i_field (h10_aux g)) <=>
       (?cA. cA IN ring_carrier sqrt2i_field CROSS
                   ring_carrier sqrt2i_field CROSS
                   ring_carrier sqrt2i_field /\
             ?cB. cB IN ring_carrier sqrt2i_field CROSS
                        ring_carrier sqrt2i_field CROSS
                        ring_carrier sqrt2i_field /\
                  (?n. cA = h10_ltuple(h10_enc n)) /\
                  (?n. cB = h10_ltuple(h10_enc n)) /\
                  ?P Q. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve Q /\
                        cA = ec_code sqrt2i_field P /\
                        (FST cB,ring_neg sqrt2i_field (FST(SND cB)),
                         ring_mul sqrt2i_field ((&0,&0),(&1,&0))
                                  (SND(SND cB))) =
                        ec_code sqrt2i_field Q /\
                        c = ec_code sqrt2i_field (ec_add h10q_lcurve P Q))`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [EXISTS_PAIR_THM] THEN
  REWRITE_TAC[el 2 (CONJUNCTS H10_AUX_PT); H10_LTUPLE_ENC] THEN
  ASM_SMT_TAC[HDP_CODE_CARRIER; HDP_AUX_CURVE; HDP_CODE_IOTA; HDP_CODE_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Tuples: a = enc n in terms of the code of a, and the graph of addition    *)
(* on the tuples enc n in terms of the codes of the three blocks.            *)
(* ------------------------------------------------------------------------- *)

let HDP_GAMMA_TUPLE = prove
 (`!a. (?n. a = h10_enc n) <=>
       (!k. rational(a k)) /\ ?n. h10_ltuple a = h10_ltuple(h10_enc n)`,
  REWRITE_TAC[H10_LTUPLE_INJ] THEN MESON_TAC[H10_ENC_RATIONAL]);;

let HDP_LIFT_ADD = prove
 (`!m n. ec_add h10q_lcurve (h10_lift(h10_pt m)) (h10_lift(h10_pt n)) =
         h10_lift(h10_pt(m + n))`,
  SIMP_TAC[H10_PT_CLAUSES; H10_LIFT]);;

let HDP_ADD_CODES = prove
 (`!x y z.
      (?m n. x = h10_enc m /\ y = h10_enc n /\ z = h10_enc(m + n)) <=>
      (?n. h10_ltuple x = h10_ltuple(h10_enc n)) /\
      (?n. h10_ltuple y = h10_ltuple(h10_enc n)) /\
      (?P Q. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve Q /\
             h10_ltuple x = ec_code sqrt2i_field P /\
             h10_ltuple y = ec_code sqrt2i_field Q /\
             h10_ltuple z = ec_code sqrt2i_field (ec_add h10q_lcurve P Q))`,
  ASM_SMT_TAC[HDP_AUX_CURVE; H10_LTUPLE_ENC; HDP_LIFT_ADD; HDP_CODE_EQ;
    H10_LTUPLE_INJ]);;

let HDP_JOIN3 = prove
 (`!(a:((U+V)+W)->A) x y z.
        a = dio_join (dio_join x y) z <=>
        (\k. a(INL(INL k))) = x /\ (\k. a(INL(INR k))) = y /\
        (\k. a(INR k)) = z`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; dio_join; CONJ_ASSOC]);;

let HDP_ADD_TUPLE = prove
 (`!a. (?m n. a = dio_join (dio_join (h10_enc m) (h10_enc n))
                           (h10_enc(m + n))) <=>
       (!v. rational(a v)) /\
       (?n. h10_ltuple (\k. a(INL(INL k))) = h10_ltuple(h10_enc n)) /\
       (?n. h10_ltuple (\k. a(INL(INR k))) = h10_ltuple(h10_enc n)) /\
       (?P Q. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve Q /\
              h10_ltuple (\k. a(INL(INL k))) = ec_code sqrt2i_field P /\
              h10_ltuple (\k. a(INL(INR k))) = ec_code sqrt2i_field Q /\
              h10_ltuple (\k. a(INR k)) =
              ec_code sqrt2i_field (ec_add h10q_lcurve P Q))`,
  GEN_TAC THEN REWRITE_TAC[GSYM HDP_ADD_CODES; GSYM HDP_JOIN3] THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> (p <=> q /\ p)`) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FORALL_SUM_THM; dio_join; H10_ENC_RATIONAL]);;

(* ------------------------------------------------------------------------- *)
(* The quantifier over a tuple of rationals indexed by a finite type.        *)
(* ------------------------------------------------------------------------- *)

let HDP_EXISTS_TUPLE = prove
 (`!(Q:(V->real)->(K->real)->bool).
        FINITE(:K) /\
        diophantine rational_field
         {z:(V+K)->real |
            (!u. rational(z u)) /\ Q (\v. z(INL v)) (\k. z(INR k))}
        ==> diophantine rational_field
             {a:V->real | (!v. rational(a v)) /\
                          ?b. (!k. rational(b k)) /\ Q a b}`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `Q:(V->real)->(K->real)->bool`]
    SDM_EXISTS_POINT) THEN
  REWRITE_TAC[IN_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The group law of a Weierstrass curve over L on codes is Diophantine over  *)
(* Q: the graph of addition is a disjunction of five cases, with the slope   *)
(* and an inverse as unknowns in L.                                          *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_EC_ADD_DIOPHANTINE = prove
 (`!a1 a2 a3 a4 a6 c1 c2 c3.
        a1 IN ring_carrier sqrt2i_field /\ a2 IN ring_carrier sqrt2i_field /\
        a3 IN ring_carrier sqrt2i_field /\ a4 IN ring_carrier sqrt2i_field /\
        a6 IN ring_carrier sqrt2i_field /\
        sqrt2i_codefun c1 /\ sqrt2i_codefun c2 /\ sqrt2i_codefun c3
        ==> diophantine rational_field
             {a:V->real |
                (!v. rational(a v)) /\
                ?P Q. ec_curve (sqrt2i_field,a1,a2,a3,a4,a6) P /\
                      ec_curve (sqrt2i_field,a1,a2,a3,a4,a6) Q /\
                      c1 a = ec_code sqrt2i_field P /\
                      c2 a = ec_code sqrt2i_field Q /\
                      c3 a = ec_code sqrt2i_field
                              (ec_add (sqrt2i_field,a1,a2,a3,a4,a6) P Q)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `a:V->real` (ISPECL
   (`sqrt2i_field`::dest_list
     `[a1:(real#real)#(real#real); a2; a3; a4; a6;
       FST(c1(a:V->real)); FST(SND(c1 a)); SND(SND(c1 a));
       FST(c2 a); FST(SND(c2 a)); SND(SND(c2 a));
       FST(c3 a); FST(SND(c3 a)); SND(SND(c3 a))]`)
   EC_ADD_CODE_CASES)) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD; ec_curve;
                  ISPEC `sqrt2i_field` EC_CODE_CURVE_CASES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  HDC_TAC [] []);;

let H10_LADD_DIOPHANTINE = prove
 (`!c1 c2 c3.
        sqrt2i_codefun c1 /\ sqrt2i_codefun c2 /\ sqrt2i_codefun c3
        ==> diophantine rational_field
             {a:V->real |
                (!v. rational(a v)) /\
                ?P Q. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve Q /\
                      c1 a = ec_code sqrt2i_field P /\
                      c2 a = ec_code sqrt2i_field Q /\
                      c3 a = ec_code sqrt2i_field (ec_add h10q_lcurve P Q)}`,
  ASM_SIMP_TAC[HDP_LCURVE; SQRT2I_EC_ADD_DIOPHANTINE; RING_0]);;

let H10_LSUB_DIOPHANTINE = prove
 (`!c1 c2 c3.
        sqrt2i_codefun c1 /\ sqrt2i_codefun c2 /\ sqrt2i_codefun c3
        ==> diophantine rational_field
             {a:V->real |
                (!v. rational(a v)) /\
                ?P U. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve U /\
                      c1 a = ec_code sqrt2i_field P /\
                      c2 a = ec_code sqrt2i_field U /\
                      c3 a = ec_code sqrt2i_field
                              (ec_map sqrt2i_sigma
                                (ec_add h10q_lcurve P
                                   (ec_neg h10q_lcurve U)))}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HDP_LSUB_CODES] THEN
  HDC_TAC [H10_LADD_DIOPHANTINE] []);;

(* ------------------------------------------------------------------------- *)
(* Multiples on E: by induction, for codes read off two blocks of twelve     *)
(* coordinates, then at arbitrary code maps.                                 *)
(* ------------------------------------------------------------------------- *)

let HDP_LMUL_BASIC = prove
 (`!k. diophantine rational_field
        {b:(num+num)->real |
           (!u. rational(b u)) /\
           ?P. ec_curve h10q_lcurve P /\
               (((b(INL 0),b(INL 1)),(b(INL 2),b(INL 3))),
                ((b(INL 4),b(INL 5)),(b(INL 6),b(INL 7))),
                ((b(INL 8),b(INL 9)),(b(INL 10),b(INL 11)))) =
               ec_code sqrt2i_field P /\
               (((b(INR 0),b(INR 1)),(b(INR 2),b(INR 3))),
                ((b(INR 4),b(INR 5)),(b(INR 6),b(INR 7))),
                ((b(INR 8),b(INR 9)),(b(INR 10),b(INR 11)))) =
               ec_code sqrt2i_field (group_pow (ec_group h10q_lcurve) P k)}`,
  INDUCT_TAC THEN REWRITE_TAC[HDP_LMUL_CODES; ec_code] THENL
   [HDC_TAC [H10_LADD_DIOPHANTINE] [];
    FIRST_X_ASSUM(fun th ->
      HDC_TAC [MATCH_MP HDC_CODE_SUBST2 th; H10_LADD_DIOPHANTINE] [])]);;

let H10_LMUL_DIOPHANTINE = prove
 (`!k c1 c2.
        sqrt2i_codefun c1 /\ sqrt2i_codefun c2
        ==> diophantine rational_field
             {a:V->real |
                (!v. rational(a v)) /\
                ?P. ec_curve h10q_lcurve P /\
                    c1 a = ec_code sqrt2i_field P /\
                    c2 a = ec_code sqrt2i_field
                            (group_pow (ec_group h10q_lcurve) P k)}`,
  X_GEN_TAC `k:num` THEN
  MATCH_ACCEPT_TAC(MATCH_MP HDC_CODE_SUBST2 (SPEC `k:num` HDP_LMUL_BASIC)));;

(* ------------------------------------------------------------------------- *)
(* The codes of the points of Gamma and of the auxiliary points.             *)
(* ------------------------------------------------------------------------- *)

let H10_GAMMA_CODE_DIOPHANTINE = prove
 (`!c. sqrt2i_codefun c
       ==> diophantine rational_field
            {a:V->real |
               (!v. rational(a v)) /\ ?n. c a = h10_ltuple(h10_enc n)}`,
  X_CHOOSE_THEN `k:num` (fun th -> REWRITE_TAC[th]) HDP_GAMMA_CODES THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HDP_EXISTS_TUPLE THEN
  REWRITE_TAC[H10COORD_FINITE] THEN
  HDC_TAC [H10_LMUL_DIOPHANTINE] [H10_LTUPLE_CODEFUN]);;

let H10_AUX_CODE_DIOPHANTINE = prove
 (`!c. sqrt2i_codefun c
       ==> diophantine rational_field
            {a:V->real |
               (!v. rational(a v)) /\
               ?g. c a = ec_code sqrt2i_field (h10_aux g)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HDP_AUX_CODES] THEN
  HDC_TAC [H10_GAMMA_CODE_DIOPHANTINE; H10_LADD_DIOPHANTINE] []);;

(* ------------------------------------------------------------------------- *)
(* The tuples enc n form a Diophantine set, and so does the graph of         *)
(* addition on them.                                                         *)
(* ------------------------------------------------------------------------- *)

let H10_GAMMA_DIOPHANTINE = prove
 (`diophantine rational_field {a:h10coord->real | ?n. a = h10_enc n}`,
  REWRITE_TAC[HDP_GAMMA_TUPLE] THEN
  MATCH_MP_TAC H10_GAMMA_CODE_DIOPHANTINE THEN
  REWRITE_TAC[REWRITE_RULE[ETA_AX]
   (ISPEC `\k:h10coord. k` H10_LTUPLE_CODEFUN)]);;

let H10_ADD_DIOPHANTINE = prove
 (`diophantine rational_field
    {a:((h10coord+h10coord)+h10coord)->real |
       ?m n. a = dio_join (dio_join (h10_enc m) (h10_enc n))
                          (h10_enc(m + n))}`,
  REWRITE_TAC[HDP_ADD_TUPLE] THEN
  HDC_TAC [H10_GAMMA_CODE_DIOPHANTINE; H10_LADD_DIOPHANTINE]
          [H10_LTUPLE_CODEFUN]);;
