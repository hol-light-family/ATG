(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the relations of the gadget are           *)
(* Diophantine over the rational field.                                      *)
(*                                                                           *)
(* The relations of H10/defs.ml between points of the group Gamma of the     *)
(* points h10_pt n -- the condition C(P1,P2;xi) (h10_cond), the test         *)
(* relation (h10_test) and the squaring relation (h10_sq), after M. Bhargava *)
(* and A. Burungale, "A Diophantine definition of Z in Q", section 5 -- are  *)
(* Diophantine over Q when the points are given by their codes. The code of  *)
(* a point over L = Q(sqrt 2,i) is the triple (flag,x,y) of elements of L of *)
(* Elliptic/eccode.ml, with (0,0,0) for the point at infinity, and the point *)
(* h10_pt n has the code h10_ltuple(h10_enc n). All sets are sets of tuples  *)
(* a of rationals on an arbitrary index type, and a code is given as a       *)
(* polynomial map of the tuple (sqrt2i_codefun, H10/diocalc.ml).             *)
(*                                                                           *)
(* Each relation is first shown to be equivalent to a formula built from     *)
(* Diophantine relations between codes by conjunction and by quantifiers     *)
(* over rationals, elements of L and codes (the theorems HDG_..._CODES);     *)
(* such a formula defines a Diophantine set by the calculus of               *)
(* H10/diocalc.ml.                                                           *)
(*                                                                           *)
(* - The nine test values of a triple of auxiliary points are field          *)
(*   expressions of the codes of the six points U_j and sigma(P_j - U_j)     *)
(*   (h10_ctvals, H10_TVALS_CODES): 1/x and the parameter t = x/y vanish at  *)
(*   the code (0,0,0) as they do at the point at infinity. Hence "no test    *)
(*   value X has R + X^2 = 0, and w is the product of the R/(R + X^2)" is a  *)
(*   Diophantine relation between six codes, a rational R and an element w   *)
(*   of L (H10_TVALS_DIOPHANTINE). For a triple the product lies in L        *)
(*   (H10_W_CARRIER).                                                        *)
(* - A triple and its product (H10_TRIPLE_DIOPHANTINE): the points U_j are   *)
(*   auxiliary points, the points sigma(P_j - U_j) are obtained by the group *)
(*   law on codes, and U_0 and sigma(P_0 - U_0) are affine, that is, their   *)
(*   codes have the flag 1.                                                  *)
(* - The condition (H10_COND_DIOPHANTINE): the sextic is nonzero at xi, and  *)
(*   there are six triples with their products w_1,...,w_6 and four          *)
(*   rationals c, s, t, z subject to two polynomial equations, one of them   *)
(*   in the norm of (1 - w_1)...(1 - w_6).                                   *)
(* - The test relation, for a list of polynomial functions of the tuple      *)
(*   (H10_TEST_DIOPHANTINE), and the squaring relation, where the list       *)
(*   consists of the rational coordinates of x([m0] P1) and x([m0] P2), read *)
(*   off the codes of these two multiples (H10_SQ_CODE_DIOPHANTINE). For     *)
(*   pairs of tuples of the model this is H10_SQ_DIOPHANTINE: the set of all *)
(*   pairs (h10_enc n1,h10_enc n2) with h10_sq m0 (h10_pt n1,h10_pt n2) is   *)
(*   Diophantine over Q, for every m0.                                       *)
(* ========================================================================= *)

needs "Elliptic/eccode.ml";;
needs "H10/defs.ml";;
needs "H10/model.ml";;
needs "H10/diocalc.ml";;
needs "H10/diopoints.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Two facts about lists: a property of all members of an explicit list, and *)
(* the lists of length six.                                                  *)
(* ------------------------------------------------------------------------- *)

let HDG_FORALL_MEM = prove
 (`(!P. (!x:A. MEM x [] ==> P x) <=> T) /\
   (!P h t. (!x:A. MEM x (CONS h t) ==> P x) <=>
            P h /\ (!x. MEM x t ==> P x))`,
  REWRITE_TAC[MEM] THEN MESON_TAC[]);;

let HDG_LENGTH_6 = prove
 (`!l:A list. LENGTH l = 6 <=> ?x1 x2 x3 x4 x5 x6. l = [x1;x2;x3;x4;x5;x6]`,
  GEN_TAC THEN
  REWRITE_TAC[num_CONV `6`; num_CONV `5`; num_CONV `4`; num_CONV `3`;
              num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The parameter t = x / y and the nine test values, as functions of codes.  *)
(* ------------------------------------------------------------------------- *)

let h10_ctc = new_definition
 `h10_ctc
    (c:((real#real)#(real#real))#((real#real)#(real#real))#
       ((real#real)#(real#real))) =
        ring_div sqrt2i_field (FST(SND c)) (SND(SND c))`;;

let h10_ctvals = new_definition
 `h10_ctvals
    (u0:((real#real)#(real#real))#((real#real)#(real#real))#
        ((real#real)#(real#real)),
     u1:((real#real)#(real#real))#((real#real)#(real#real))#
        ((real#real)#(real#real)),
     u2:((real#real)#(real#real))#((real#real)#(real#real))#
        ((real#real)#(real#real)))
    (v0:((real#real)#(real#real))#((real#real)#(real#real))#
        ((real#real)#(real#real)),
     v1:((real#real)#(real#real))#((real#real)#(real#real))#
        ((real#real)#(real#real)),
     v2:((real#real)#(real#real))#((real#real)#(real#real))#
        ((real#real)#(real#real))) =
        [ring_inv sqrt2i_field (FST(SND u0));
         ring_inv sqrt2i_field (FST(SND u1));
         ring_inv sqrt2i_field (FST(SND u2));
         ring_inv sqrt2i_field (FST(SND v0));
         ring_inv sqrt2i_field (FST(SND v1));
         ring_inv sqrt2i_field (FST(SND v2));
         ring_sub sqrt2i_field
           (ring_div sqrt2i_field (h10_ctc u1) (h10_ctc u0))
           (ring_div sqrt2i_field (h10_ctc v1) (h10_ctc v0));
         ring_sub sqrt2i_field
           (ring_div sqrt2i_field (h10_ctc u2) (h10_ctc u0))
           (ring_div sqrt2i_field (h10_ctc v2) (h10_ctc v0));
         ring_sub sqrt2i_field
           (ring_pow sqrt2i_field
              (ring_div sqrt2i_field (h10_ctc u1) (h10_ctc u0)) 2)
           (ring_div sqrt2i_field (h10_ctc u2) (h10_ctc u0))]`;;

(* The reciprocal of the x-coordinate, with value 0 at the point at          *)
(* infinity, is the inverse of the x-entry of the code, since ring_inv 0 is  *)
(* 0; and the parameter t is h10_ctc of the code. So the nine test values of *)
(* a triple are the values h10_ctvals of the six codes.                      *)

let HDG_RHO_CODE = prove
 (`!U. h10_rho U =
       ring_inv sqrt2i_field (FST(SND(ec_code sqrt2i_field U)))`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; h10_rho; ec_code;
              RING_INV_0]);;

let H10_TVALS_CODES = prove
 (`!P1 P2 U0 U1 U2.
        h10_tvals (P1,P2) (U0,U1,U2) =
        h10_ctvals
         (ec_code sqrt2i_field U0,ec_code sqrt2i_field U1,
          ec_code sqrt2i_field U2)
         (ec_code sqrt2i_field (h10_cpt (h10_pt(&1)) U0),
          ec_code sqrt2i_field (h10_cpt P1 U1),
          ec_code sqrt2i_field (h10_cpt P2 U2))`,
  REWRITE_TAC[h10_tvals; h10_ctvals; h10_tq; h10_ctc; HDG_RHO_CODE;
              EC_CODE_TCOORD]);;

(* ------------------------------------------------------------------------- *)
(* The product of the R / (R + X^2) over the test values lies in L.          *)
(* ------------------------------------------------------------------------- *)

let HDG_W_CARRIER = prove
 (`!r l. rational r /\ ALL (\X. X IN ring_carrier sqrt2i_field) l
         ==> h10_w r l IN ring_carrier sqrt2i_field`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[h10_w] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; ALL; RING_1] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[h10_hr; RING_DIV; RING_ADD; RING_POW;
    SQRT2I_FIELD_CLAUSES; RATIONAL_NUM]);;

let H10_W_CARRIER = prove
 (`!r n1 n2 u.
        rational r /\ h10_triple u
        ==> h10_w r (h10_tvals (h10_pt n1,h10_pt n2) u) IN
            ring_carrier sqrt2i_field`,
  ASM_SMT_TAC[HDG_W_CARRIER; H10_TVALS_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Codes of points over L: the code determines the point, the flag is 1      *)
(* exactly for the affine points, and the codes of the points used below are *)
(* triples of elements of L.                                                 *)
(* ------------------------------------------------------------------------- *)

let HDG_CURVE_CODE = prove
 (`!E P. ec_curve E P
         ==> ec_code (FST E) P IN
             ring_carrier (FST E) CROSS ring_carrier (FST E) CROSS
             ring_carrier (FST E:A ring)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MATCH_ACCEPT_TAC EC_CODE_CARRIER);;

let HDG_CODE = prove
 (`(!P Q. ec_code sqrt2i_field P = ec_code sqrt2i_field Q <=> P = Q) /\
   (!P. FST(ec_code sqrt2i_field P) = ring_1 sqrt2i_field <=> ~(P = NONE)) /\
   (!n P. h10_ltuple(h10_enc n) = ec_code sqrt2i_field P <=>
          P = h10_lift(h10_pt n)) /\
   (!n P. ec_code sqrt2i_field P = h10_ltuple(h10_enc n) <=>
          P = h10_lift(h10_pt n))`,
  ASM_SMT_TAC[H10_LTUPLE_ENC; EC_CODE_EQ; EC_CODE_NONE;
    SQRT2I_FIELD_NUMBER_FIELD]);;

let HDG_CODE_CARRIER = prove
 (`(!g. ec_code sqrt2i_field (h10_aux g) IN
        ring_carrier sqrt2i_field CROSS ring_carrier sqrt2i_field CROSS
        ring_carrier sqrt2i_field) /\
   (!n g. ec_code sqrt2i_field (h10_cpt (h10_pt n) (h10_aux g)) IN
          ring_carrier sqrt2i_field CROSS ring_carrier sqrt2i_field CROSS
          ring_carrier sqrt2i_field) /\
   (!n. h10_ltuple(h10_enc n) IN
        ring_carrier sqrt2i_field CROSS ring_carrier sqrt2i_field CROSS
        ring_carrier sqrt2i_field)`,
  ASM_SMT_TAC[H10_LTUPLE_ENC; HDG_CURVE_CODE; H10_AUX_CURVE; h10q_lcurve;
    h10q_lccurve]);;

(* The integer n is determined by the code h10_ltuple(h10_enc n).            *)

let HDG_ENC_UNWIND = prove
 (`!P n1 n2.
        (?m1 m2. h10_ltuple(h10_enc n1) = h10_ltuple(h10_enc m1) /\
                 h10_ltuple(h10_enc n2) = h10_ltuple(h10_enc m2) /\
                 P m1 m2) <=>
        P n1 n2`,
  REWRITE_TAC[H10_LTUPLE_ENC_INJ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A triple of auxiliary points with its product w, in terms of codes: the   *)
(* six codes are those of auxiliary points U_j and of the points             *)
(* sigma(P_j - U_j), the latter given by the group law, with P_0 = h10_pt 1; *)
(* the flags of U_0 and of sigma(P_0 - U_0) are 1.                           *)
(* ------------------------------------------------------------------------- *)

let HDG_TRIPLE = prove
 (`!u. h10_triple u <=>
       ?g0 g1 g2. u = (h10_aux g0,h10_aux g1,h10_aux g2) /\
                  ~(h10_aux g0 = NONE) /\
                  ~(h10_cpt (h10_pt(&1)) (h10_aux g0) = NONE)`,
  REWRITE_TAC[FORALL_PAIR_THM; h10_triple; PAIR_EQ] THEN MESON_TAC[]);;

let HDG_SUB_CODES = prove
 (`!n g v.
        (?P U. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve U /\
               h10_ltuple(h10_enc n) = ec_code sqrt2i_field P /\
               ec_code sqrt2i_field (h10_aux g) = ec_code sqrt2i_field U /\
               v = ec_code sqrt2i_field
                     (ec_map sqrt2i_sigma
                        (ec_add h10q_lcurve P (ec_neg h10q_lcurve U)))) <=>
        v = ec_code sqrt2i_field (h10_cpt (h10_pt n) (h10_aux g))`,
  REWRITE_TAC[HDG_CODE; h10_cpt] THEN MESON_TAC[H10_AUX_CURVE]);;

let HDG_TRIPLE_CODES = prove
 (`!c1 c2 r w.
        (?n1 n2 u.
            c1 = h10_ltuple(h10_enc n1) /\
            c2 = h10_ltuple(h10_enc n2) /\
            h10_triple u /\
            (!X. MEM X (h10_tvals (h10_pt n1,h10_pt n2) u)
                 ==> ~(ring_add sqrt2i_field ((r,&0),(&0,&0))
                         (ring_pow sqrt2i_field X 2) =
                       ring_0 sqrt2i_field)) /\
            w = h10_w r (h10_tvals (h10_pt n1,h10_pt n2) u)) <=>
        (?u0. u0 IN ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field /\
         ?u1. u1 IN ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field /\
         ?u2. u2 IN ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field /\
         ?v0. v0 IN ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field /\
         ?v1. v1 IN ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field /\
         ?v2. v2 IN ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field CROSS
                    ring_carrier sqrt2i_field /\
              (?n. c1 = h10_ltuple(h10_enc n)) /\
              (?n. c2 = h10_ltuple(h10_enc n)) /\
              (?g. u0 = ec_code sqrt2i_field (h10_aux g)) /\
              (?g. u1 = ec_code sqrt2i_field (h10_aux g)) /\
              (?g. u2 = ec_code sqrt2i_field (h10_aux g)) /\
              (?P U. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve U /\
                     h10_ltuple(h10_enc(&1)) = ec_code sqrt2i_field P /\
                     u0 = ec_code sqrt2i_field U /\
                     v0 = ec_code sqrt2i_field
                           (ec_map sqrt2i_sigma
                             (ec_add h10q_lcurve P
                                (ec_neg h10q_lcurve U)))) /\
              (?P U. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve U /\
                     c1 = ec_code sqrt2i_field P /\
                     u1 = ec_code sqrt2i_field U /\
                     v1 = ec_code sqrt2i_field
                           (ec_map sqrt2i_sigma
                             (ec_add h10q_lcurve P
                                (ec_neg h10q_lcurve U)))) /\
              (?P U. ec_curve h10q_lcurve P /\ ec_curve h10q_lcurve U /\
                     c2 = ec_code sqrt2i_field P /\
                     u2 = ec_code sqrt2i_field U /\
                     v2 = ec_code sqrt2i_field
                           (ec_map sqrt2i_sigma
                             (ec_add h10q_lcurve P
                                (ec_neg h10q_lcurve U)))) /\
              FST u0 = ring_1 sqrt2i_field /\
              FST v0 = ring_1 sqrt2i_field /\
              (!X. MEM X (h10_ctvals (u0,u1,u2) (v0,v1,v2))
                   ==> ~(ring_add sqrt2i_field ((r,&0),(&0,&0))
                           (ring_pow sqrt2i_field X 2) =
                         ring_0 sqrt2i_field)) /\
              w = h10_w r (h10_ctvals (u0,u1,u2) (v0,v1,v2)))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[HDG_TRIPLE] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM SDM_SUBST_VAR_TAC) THEN
    MAP_EVERY (fun t -> EXISTS_TAC t THEN REWRITE_TAC[HDG_CODE_CARRIER])
     [`ec_code sqrt2i_field (h10_aux g0)`;
      `ec_code sqrt2i_field (h10_aux g1)`;
      `ec_code sqrt2i_field (h10_aux g2)`;
      `ec_code sqrt2i_field (h10_cpt (h10_pt(&1)) (h10_aux g0))`;
      `ec_code sqrt2i_field (h10_cpt (h10_pt n1) (h10_aux g1))`;
      `ec_code sqrt2i_field (h10_cpt (h10_pt n2) (h10_aux g2))`] THEN
    ASM_REWRITE_TAC[HDG_SUB_CODES; HDG_CODE; GSYM H10_TVALS_CODES] THEN
    MESON_TAC[];
    ASM_SMT_TAC[HDG_CODE; h10_triple; H10_TVALS_CODES; h10_cpt;
      H10_LTUPLE_ENC]]);;

(* ------------------------------------------------------------------------- *)
(* The condition C(P1,P2;xi) in terms of codes: six elements w_1,...,w_6 of  *)
(* L, each the product belonging to some triple, and four rationals.         *)
(* ------------------------------------------------------------------------- *)

let HDG_R_RATIONAL = prove
 (`!x. rational x ==> rational(h10_r x)`,
  SIMP_TAC[h10_r; H10_SEXTIC_RATIONAL; RATIONAL_CLOSED]);;

let HDG_TRI_INTRO = prove
 (`!n1 n2 r u.
        h10_triple u /\
        (!X. MEM X (h10_tvals (h10_pt n1,h10_pt n2) u)
             ==> ~(ring_add sqrt2i_field ((r,&0),(&0,&0))
                     (ring_pow sqrt2i_field X 2) =
                   ring_0 sqrt2i_field))
        ==> ?m1 m2 v.
               h10_ltuple(h10_enc n1) = h10_ltuple(h10_enc m1) /\
               h10_ltuple(h10_enc n2) = h10_ltuple(h10_enc m2) /\
               h10_triple v /\
               (!X. MEM X (h10_tvals (h10_pt m1,h10_pt m2) v)
                    ==> ~(ring_add sqrt2i_field ((r,&0),(&0,&0))
                            (ring_pow sqrt2i_field X 2) =
                          ring_0 sqrt2i_field)) /\
               h10_w r (h10_tvals (h10_pt n1,h10_pt n2) u) =
               h10_w r (h10_tvals (h10_pt m1,h10_pt m2) v)`,
  MESON_TAC[]);;

let HDG_COND_CODES = prove
 (`!c1 c2 x.
        (?n1 n2. c1 = h10_ltuple(h10_enc n1) /\
                 c2 = h10_ltuple(h10_enc n2) /\
                 h10_cond (h10_pt n1,h10_pt n2) x) <=>
        rational x /\
        ~(h10_sextic x = &0) /\
        ?w1. w1 IN ring_carrier sqrt2i_field /\
        ?w2. w2 IN ring_carrier sqrt2i_field /\
        ?w3. w3 IN ring_carrier sqrt2i_field /\
        ?w4. w4 IN ring_carrier sqrt2i_field /\
        ?w5. w5 IN ring_carrier sqrt2i_field /\
        ?w6. w6 IN ring_carrier sqrt2i_field /\
             ALL (\w. ?n1 n2 u.
                         c1 = h10_ltuple(h10_enc n1) /\
                         c2 = h10_ltuple(h10_enc n2) /\
                         h10_triple u /\
                         (!X. MEM X (h10_tvals (h10_pt n1,h10_pt n2) u)
                              ==> ~(ring_add sqrt2i_field
                                      ((h10_r x,&0),(&0,&0))
                                      (ring_pow sqrt2i_field X 2) =
                                    ring_0 sqrt2i_field)) /\
                         w = h10_w (h10_r x)
                               (h10_tvals (h10_pt n1,h10_pt n2) u))
                 [w1;w2;w3;w4;w5;w6] /\
             ?c. rational c /\
             ?s. rational s /\
             ?t. rational t /\
             ?z. rational z /\
                 c * (h10_r x +
                      (&1 - sqrt2i_norm
                             (ITLIST (\w a. ring_mul sqrt2i_field
                                              (ring_sub sqrt2i_field
                                                 (ring_1 sqrt2i_field) w) a)
                                     [w1;w2;w3;w4;w5;w6]
                                     (ring_1 sqrt2i_field))) pow 2) pow 2 =
                 &2 * h10_r x /\
                 (&1 - c) * (s pow 4 - c pow 2) * (t pow 4 - c pow 2) =
                 z pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ITLIST; GSYM CONJ_ASSOC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[h10_cond; HDG_LENGTH_6] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM SDM_SUBST_VAR_TAC) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HDG_FORALL_MEM] o
      GEN_REWRITE_RULE I [HDG_FORALL_MEM]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[h10_w0; ITLIST]) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun t -> EXISTS_TAC t THEN CONJ_TAC THENL
      [MATCH_MP_TAC H10_W_CARRIER THEN ASM_SIMP_TAC[HDG_R_RATIONAL];
       ALL_TAC])
     [`h10_w (h10_r x) (h10_tvals (h10_pt n1,h10_pt n2) x1)`;
      `h10_w (h10_r x) (h10_tvals (h10_pt n1,h10_pt n2) x2)`;
      `h10_w (h10_r x) (h10_tvals (h10_pt n1,h10_pt n2) x3)`;
      `h10_w (h10_r x) (h10_tvals (h10_pt n1,h10_pt n2) x4)`;
      `h10_w (h10_r x) (h10_tvals (h10_pt n1,h10_pt n2) x5)`;
      `h10_w (h10_r x) (h10_tvals (h10_pt n1,h10_pt n2) x6)`] THEN
    REPEAT(CONJ_TAC THENL
     [MATCH_MP_TAC HDG_TRI_INTRO THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    MAP_EVERY (fun t -> EXISTS_TAC t THEN ASM_REWRITE_TAC[])
     [`c:real`; `s:real`; `t:real`; `z:real`];
    STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SDM_SUBST_VAR_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[H10_LTUPLE_ENC_INJ]) THEN
    REPEAT(FIRST_X_ASSUM SDM_SUBST_VAR_TAC) THEN
    ASM_REWRITE_TAC[HDG_ENC_UNWIND; h10_cond] THEN
    EXISTS_TAC(rand `ALL h10_triple [u;u';u'';u''';u'''';u''''']`) THEN
    MAP_EVERY EXISTS_TAC [`c:real`; `s:real`; `t:real`; `z:real`] THEN
    ASM_REWRITE_TAC[LENGTH; h10_w0; ITLIST] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[HDG_FORALL_MEM]]);;

(* ------------------------------------------------------------------------- *)
(* The test relation in terms of codes.                                      *)
(* ------------------------------------------------------------------------- *)

let HDG_TEST_CODES = prove
 (`!c1 c2 l.
        (?n1 n2. c1 = h10_ltuple(h10_enc n1) /\
                 c2 = h10_ltuple(h10_enc n2) /\
                 h10_test (h10_pt n1,h10_pt n2) l) <=>
        ?s. rational s /\
            (?n1 n2. c1 = h10_ltuple(h10_enc n1) /\
                     c2 = h10_ltuple(h10_enc n2) /\
                     h10_cond (h10_pt n1,h10_pt n2) s) /\
            ALL (\b. ?n1 n2. c1 = h10_ltuple(h10_enc n1) /\
                             c2 = h10_ltuple(h10_enc n2) /\
                             h10_cond (h10_pt n1,h10_pt n2) (s + b)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[h10_test; GSYM ALL_MEM] THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `s:real` THEN ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s:real` MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n1:int` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n2:int` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `s:real` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[HDG_ENC_UNWIND]]);;

(* ------------------------------------------------------------------------- *)
(* The squaring relation in terms of codes: the codes d1, d2 of [m0] P1 and  *)
(* [m0] P2 are obtained by the group law over L, and the four rational       *)
(* coordinates of the two x-coordinates are entries of d1 and d2.            *)
(* ------------------------------------------------------------------------- *)

let HDG_LIFT_POW = prove
 (`!n k. group_pow (ec_group h10q_lcurve) (h10_lift(h10_pt n)) k =
         h10_lift(h10_pt(&k * n))`,
  SIMP_TAC[H10_LIFT_POW; H10_PT_CLAUSES]);;

let HDG_MUL_CODES = prove
 (`!m0 n d.
        (?P. ec_curve h10q_lcurve P /\
             h10_ltuple(h10_enc n) = ec_code sqrt2i_field P /\
             d = ec_code sqrt2i_field
                  (group_pow (ec_group h10q_lcurve) P m0)) <=>
        d = h10_ltuple(h10_enc(&m0 * n))`,
  REWRITE_TAC[HDG_CODE] THEN
  MESON_TAC[H10_AUX_CURVE; HDG_LIFT_POW; H10_LTUPLE_ENC]);;

let HDG_LTUPLE_X = prove
 (`!n. FST(FST(FST(SND(h10_ltuple(h10_enc n))))) = h10_x0(h10_pt n) /\
       SND(FST(FST(SND(h10_ltuple(h10_enc n))))) = h10_x1(h10_pt n)`,
  REWRITE_TAC[h10_ltuple; H10_ENC_CLAUSES]);;

let HDG_SQ_CODES = prove
 (`!m0 c1 c2.
        (?n1 n2. c1 = h10_ltuple(h10_enc n1) /\
                 c2 = h10_ltuple(h10_enc n2) /\
                 h10_sq m0 (h10_pt n1,h10_pt n2)) <=>
        ?d1. d1 IN ring_carrier sqrt2i_field CROSS
                   ring_carrier sqrt2i_field CROSS
                   ring_carrier sqrt2i_field /\
        ?d2. d2 IN ring_carrier sqrt2i_field CROSS
                   ring_carrier sqrt2i_field CROSS
                   ring_carrier sqrt2i_field /\
             (?P. ec_curve h10q_lcurve P /\
                  c1 = ec_code sqrt2i_field P /\
                  d1 = ec_code sqrt2i_field
                        (group_pow (ec_group h10q_lcurve) P m0)) /\
             (?P. ec_curve h10q_lcurve P /\
                  c2 = ec_code sqrt2i_field P /\
                  d2 = ec_code sqrt2i_field
                        (group_pow (ec_group h10q_lcurve) P m0)) /\
             (?n1 n2. c1 = h10_ltuple(h10_enc n1) /\
                      c2 = h10_ltuple(h10_enc n2) /\
                      h10_test (h10_pt n1,h10_pt n2)
                       [FST(FST(FST(SND d1))); SND(FST(FST(SND d1)));
                        FST(FST(FST(SND d2))); SND(FST(FST(SND d2)))])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[h10_sq; H10_PT_CLAUSES] THEN EQ_TAC THENL
   [ASM_SMT_TAC[HDG_CODE_CARRIER; HDG_MUL_CODES; HDG_LTUPLE_X];
    ASM_SMT_TAC[HDG_CODE; HDG_LIFT_POW; HDG_LTUPLE_X]]);;

(* ------------------------------------------------------------------------- *)
(* The relations are Diophantine. The nine test values are field expressions *)
(* of the six codes, so the conditions on them are conditions on functions   *)
(* with a Diophantine graph.                                                 *)
(* ------------------------------------------------------------------------- *)

let H10_TVALS_DIOPHANTINE = prove
 (`!u0 u1 u2 v0 v1 v2 r w.
        sqrt2i_codefun u0 /\ sqrt2i_codefun u1 /\ sqrt2i_codefun u2 /\
        sqrt2i_codefun v0 /\ sqrt2i_codefun v1 /\ sqrt2i_codefun v2 /\
        ring_polyfun rational_field r /\ sqrt2i_polyfun w
        ==> diophantine rational_field
             {a:V->real |
                (!v. rational(a v)) /\
                (!X. MEM X (h10_ctvals (u0 a,u1 a,u2 a) (v0 a,v1 a,v2 a))
                     ==> ~(ring_add sqrt2i_field ((r a,&0),(&0,&0))
                             (ring_pow sqrt2i_field X 2) =
                           ring_0 sqrt2i_field)) /\
                w a = h10_w (r a)
                       (h10_ctvals (u0 a,u1 a,u2 a) (v0 a,v1 a,v2 a))}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[h10_ctvals; h10_ctc; h10_w; h10_hr; ITLIST; HDG_FORALL_MEM] THEN
  HDC_TAC [] []);;

(* A triple with its product: six unknown codes.                             *)

let H10_TRIPLE_DIOPHANTINE = prove
 (`!c1 c2 r w.
        sqrt2i_codefun c1 /\ sqrt2i_codefun c2 /\
        ring_polyfun rational_field r /\ sqrt2i_polyfun w
        ==> diophantine rational_field
             {a:V->real |
                (!v. rational(a v)) /\
                ?n1 n2 u.
                   c1 a = h10_ltuple(h10_enc n1) /\
                   c2 a = h10_ltuple(h10_enc n2) /\
                   h10_triple u /\
                   (!X. MEM X (h10_tvals (h10_pt n1,h10_pt n2) u)
                        ==> ~(ring_add sqrt2i_field ((r a,&0),(&0,&0))
                                (ring_pow sqrt2i_field X 2) =
                              ring_0 sqrt2i_field)) /\
                   w a = h10_w (r a)
                          (h10_tvals (h10_pt n1,h10_pt n2) u)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HDG_TRIPLE_CODES] THEN
  HDC_TAC [H10_GAMMA_CODE_DIOPHANTINE; H10_AUX_CODE_DIOPHANTINE;
           H10_LSUB_DIOPHANTINE; H10_TVALS_DIOPHANTINE]
          [H10_LTUPLE_ENC_CODEFUN]);;

(* The condition: six unknown elements of L and four unknown rationals; the  *)
(* norm is a polynomial in the coordinates.                                  *)

let H10_COND_DIOPHANTINE = prove
 (`!c1 c2 xi.
        sqrt2i_codefun c1 /\ sqrt2i_codefun c2 /\
        ring_polyfun rational_field xi
        ==> diophantine rational_field
             {a:V->real |
                (!v. rational(a v)) /\
                ?n1 n2. c1 a = h10_ltuple(h10_enc n1) /\
                        c2 a = h10_ltuple(h10_enc n2) /\
                        h10_cond (h10_pt n1,h10_pt n2) (xi a)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[HDG_COND_CODES; ALL; ITLIST; h10_r; h10_sextic;
              GSYM CONJ_ASSOC] THEN
  HDC_TAC [H10_TRIPLE_DIOPHANTINE] []);;

(* The test relation, for a list of polynomial functions of the tuple: one   *)
(* unknown rational s, and the condition at s and at each s + b.             *)

let H10_TEST_DIOPHANTINE = prove
 (`!c1 c2 bs.
        sqrt2i_codefun c1 /\ sqrt2i_codefun c2 /\
        ALL (ring_polyfun rational_field) bs
        ==> diophantine rational_field
             {a:V->real |
                (!v. rational(a v)) /\
                ?n1 n2. c1 a = h10_ltuple(h10_enc n1) /\
                        c2 a = h10_ltuple(h10_enc n2) /\
                        h10_test (h10_pt n1,h10_pt n2)
                                 (MAP (\b. b a) bs)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[HDG_TEST_CODES; ALL_MAP; o_DEF] THEN
  HDC_TAC [H10_COND_DIOPHANTINE] [] THEN
  MATCH_MP_TAC HDC_ALL THEN X_GEN_TAC `b:(V->real)->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_polyfun rational_field (b:(V->real)->real)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM]; HDC_TAC [H10_COND_DIOPHANTINE] []]);;

let HDG_TEST4_DIOPHANTINE = prove
 (`!c1 c2 b1 b2 b3 b4.
        sqrt2i_codefun c1 /\ sqrt2i_codefun c2 /\
        ring_polyfun rational_field b1 /\ ring_polyfun rational_field b2 /\
        ring_polyfun rational_field b3 /\ ring_polyfun rational_field b4
        ==> diophantine rational_field
             {a:V->real |
                (!v. rational(a v)) /\
                ?n1 n2. c1 a = h10_ltuple(h10_enc n1) /\
                        c2 a = h10_ltuple(h10_enc n2) /\
                        h10_test (h10_pt n1,h10_pt n2)
                                 [b1 a; b2 a; b3 a; b4 a]}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`c1:(V->real)->((real#real)#(real#real))#((real#real)#(real#real))#
                   ((real#real)#(real#real))`;
    `c2:(V->real)->((real#real)#(real#real))#((real#real)#(real#real))#
                   ((real#real)#(real#real))`;
    `[b1;b2;b3;b4]:((V->real)->real)list`] H10_TEST_DIOPHANTINE) THEN
  ASM_REWRITE_TAC[ALL; MAP]);;

(* Squaring: two unknown codes, those of [m0] P1 and [m0] P2.                *)

let H10_SQ_CODE_DIOPHANTINE = prove
 (`!m0 c1 c2.
        sqrt2i_codefun c1 /\ sqrt2i_codefun c2
        ==> diophantine rational_field
             {a:V->real |
                (!v. rational(a v)) /\
                ?n1 n2. c1 a = h10_ltuple(h10_enc n1) /\
                        c2 a = h10_ltuple(h10_enc n2) /\
                        h10_sq m0 (h10_pt n1,h10_pt n2)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HDG_SQ_CODES] THEN
  HDC_TAC [H10_LMUL_DIOPHANTINE; HDG_TEST4_DIOPHANTINE] []);;

(* The squaring relation on pairs of tuples of the model.                    *)

let H10_SQ_DIOPHANTINE = prove
 (`!m0. diophantine rational_field
         {a:(h10coord+h10coord)->real |
            ?n1 n2. a = dio_join (h10_enc n1) (h10_enc n2) /\
                    h10_sq m0 (h10_pt n1,h10_pt n2)}`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`m0:num`;
    `\a:(h10coord+h10coord)->real. h10_ltuple (\k. a(INL k))`;
    `\a:(h10coord+h10coord)->real. h10_ltuple (\k. a(INR k))`]
   H10_SQ_CODE_DIOPHANTINE) THEN
  REWRITE_TAC[ISPEC `INL:h10coord->h10coord+h10coord` H10_LTUPLE_CODEFUN;
              ISPEC `INR:h10coord->h10coord+h10coord` H10_LTUPLE_CODEFUN] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `a:(h10coord+h10coord)->real` THEN
  REWRITE_TAC[H10_LTUPLE_INJ; FUN_EQ_THM; FORALL_SUM_THM; dio_join;
              GSYM CONJ_ASSOC] THEN
  ASM_SMT_TAC[H10_ENC_RATIONAL]);;
