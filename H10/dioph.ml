(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the Diophantine relations by which the    *)
(* integers form a Diophantine subset of Q and the points a Diophantine      *)
(* model of Z.                                                               *)
(*                                                                           *)
(* The integer n is represented by the point h10_pt n of the curve of        *)
(* H10/defs.ml, and that point by the tuple h10_enc n of five rational       *)
(* numbers, a flag and the four coordinates of the point (M. Bhargava and    *)
(* A. Burungale, "A Diophantine definition of Z in Q", sections 1, 5 and 6;  *)
(* for Diophantine models, G. Cornelissen and K. Zahidi, "Topology of        *)
(* Diophantine sets: remarks on Mazur's conjectures"). The set of these      *)
(* tuples, the graph of addition on them and the relation h10_sq m0 between  *)
(* two of them are Diophantine over Q (H10/diopoints.ml, H10/diogadget.ml).  *)
(* This file draws the consequences.                                         *)
(*                                                                           *)
(* - H10_PREMODEL: h10_enc is a premodel of Z in the sense of                *)
(*   Elliptic/diomodel.ml, with the relation h10_sq m0 in the place of the   *)
(*   graph of squaring. That relation is contained in the graph if           *)
(*   h10_sq m0 holds only for n2 = n1^2 (H10_SQ_SUBSET_SQUARES), and         *)
(*   contains it if h10_sq m0 holds for all such pairs                       *)
(*   (H10_SQUARES_SUBSET_SQ). So the constructions of Elliptic/diomodel.ml   *)
(*   give Diophantine sets for the order, the products and the powers of 3   *)
(*   of the indices, each inside its target in the first case and            *)
(*   containing it in the second.                                            *)
(*                                                                           *)
(* - H10_INT_DIOPHANTINE: the relation h10_int m1 N3 b n between a rational  *)
(*   number b and the point of index n (after Proposition 4.2 of "Hilbert's  *)
(*   tenth problem over number fields" by the same authors) is given by a    *)
(*   Diophantine relation R between b and the tuple h10_enc n: R is sound    *)
(*   for h10_int if h10_sq m0 holds only for squares, and complete if it     *)
(*   holds for all of them. R asks for the tuples of the indices -n, m,      *)
(*   3^m, 3^m N3 and n 3^m N3, with m1 <= m, n <= m and -n <= m, tied to     *)
(*   one another by the sets above; for the test relation at the pair        *)
(*   (O, h10_pt m) with the list [b]; and for the equation                   *)
(*   t(U) - b t(V) = t(V)^2 Y with both coordinates of Y integral at 3.      *)
(*   Here t = x / y, and the equation over F = Q(sqrt 2) is the same         *)
(*   equation over L = F(i) between the values of t at the lifted points     *)
(*   (HDF_INT_EQUATION), which are Diophantine functions of the tuples in    *)
(*   the sense of H10/diocalc.ml; integrality at 3 is Diophantine by         *)
(*   Elliptic/zpdioph.ml.                                                    *)
(*                                                                           *)
(* The two theorems that follow from these stand in                          *)
(* H10/hilbert_tenth_over_q.ml:                                              *)
(*                                                                           *)
(* - H10Q_INTEGERS_DIOPHANTINE: the integers are a Diophantine subset of Q,  *)
(*   namely the set of all b that R relates to some h10_enc n, for m0, m1    *)
(*   beyond the bounds of H10/squaring.ml and H10/integers.ml and a          *)
(*   suitable N3.                                                            *)
(*                                                                           *)
(* - H10Q_INTEGERS_MODEL: h10_enc is a Diophantine model of Z over Q: the    *)
(*   graph of squaring on the tuples is Diophantine, since it is the         *)
(*   relation h10_sq m0 for large m0.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

(* The proof of the abc conjecture, which H10/squaring.ml needs for the      *)
(* height bound, is loaded first, as in H10/hilbert_tenth_over_q.ml: its     *)
(* files load the complex library whole (Multivariate/make_complex.ml),      *)
(* which cannot be read after its parts, and they leave type_invention_error *)
(* on; the files of this directory are read in the state in which HOL Light  *)
(* starts.                                                                   *)

needs "ABC/abc_app_odd_radical.ml";;
type_invention_error := false;;
needs "Elliptic/zpdioph.ml";;
needs "H10/diogadget.ml";;
needs "H10/squaring.ml";;
needs "H10/integers.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The premodel, and the relation h10_sq m0 against the graph of squaring.   *)
(* ------------------------------------------------------------------------- *)

let H10_PREMODEL = prove
 (`!m0. dio_premodel rational_field h10_enc
         {a:(h10coord+h10coord)->real |
            ?n1 n2. a = dio_join (h10_enc n1) (h10_enc n2) /\
                    h10_sq m0 (h10_pt n1,h10_pt n2)}`,
  REWRITE_TAC[dio_premodel; H10COORD_FINITE; H10_ENC_INJ;
              H10_GAMMA_DIOPHANTINE; H10_ADD_DIOPHANTINE;
              H10_SQ_DIOPHANTINE]);;

let H10_SQ_SUBSET_SQUARES = prove
 (`!m0. (!n1 n2. h10_sq m0 (h10_pt n1,h10_pt n2) ==> n2 = n1 pow 2)
        ==> {a:(h10coord+h10coord)->real |
               ?n1 n2. a = dio_join (h10_enc n1) (h10_enc n2) /\
                       h10_sq m0 (h10_pt n1,h10_pt n2)} SUBSET
            {a | ?n. a = dio_join (h10_enc n) (h10_enc(n pow 2))}`,
  ASM_SMT_TAC[]);;

let H10_SQUARES_SUBSET_SQ = prove
 (`!m0. (!n. h10_sq m0 (h10_pt n,h10_pt(n pow 2)))
        ==> {a | ?n. a = dio_join (h10_enc n) (h10_enc(n pow 2))} SUBSET
            {a:(h10coord+h10coord)->real |
               ?n1 n2. a = dio_join (h10_enc n1) (h10_enc n2) /\
                       h10_sq m0 (h10_pt n1,h10_pt n2)}`,
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The equation of h10_int, carried from F to L.                             *)
(* ------------------------------------------------------------------------- *)

(* A homomorphism of fields commutes with the parameter t = x / y of the     *)
(* points of a curve.                                                        *)

let HDF_TCOORD_MAP = prove
 (`!(k:A ring) (k':B ring) h a1 a2 a3 a4 a6 Q.
        field k /\ ring_homomorphism (k,k') h /\
        ec_curve (k,a1,a2,a3,a4,a6) Q
        ==> nf_ec_tcoord k' (ec_map h Q) = h (nf_ec_tcoord k Q)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; nf_ec_tcoord;
              ec_curve] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; FIELD_HOMOMORPHISM_DIV]);;

(* The value of t at the lift to L of the point of index n, as a function of *)
(* the tuple h10_enc n, is the image in L of the value of t at the point.    *)

let HDF_CTC_ENC = prove
 (`!n. h10_ctc(h10_ltuple(h10_enc n)) =
       (nf_ec_tcoord sqrt2_field (h10_pt n),(&0,&0))`,
  GEN_TAC THEN
  ASM_SMT_TAC[H10_LTUPLE_ENC; h10_ctc; EC_CODE_TCOORD; h10_lift;
    HDF_TCOORD_MAP; h10q_curve; H10_PT_CLAUSES; SQRT2_FIELD_NUMBER_FIELD;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; SQRT2I_EMBED]);;

(* Hence the equation over L between these functions of the tuples is the    *)
(* equation over F; in coordinates the ring operations of L restrict to      *)
(* those of F, for all real arguments.                                       *)

let HDF_INT_EQUATION = prove
 (`!n1 n2 b y1 y2.
        ring_sub sqrt2i_field
          (h10_ctc(h10_ltuple(h10_enc n1)))
          (ring_mul sqrt2i_field ((b,&0),(&0,&0))
             (h10_ctc(h10_ltuple(h10_enc n2)))) =
        ring_mul sqrt2i_field
          (ring_pow sqrt2i_field
             (h10_ctc(h10_ltuple(h10_enc n2))) 2)
          ((y1,y2),(&0,&0)) <=>
        ring_sub sqrt2_field
          (nf_ec_tcoord sqrt2_field (h10_pt n1))
          (ring_mul sqrt2_field (b,&0)
             (nf_ec_tcoord sqrt2_field (h10_pt n2))) =
        ring_mul sqrt2_field
          (ring_pow sqrt2_field
             (nf_ec_tcoord sqrt2_field (h10_pt n2)) 2) (y1,y2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HDF_CTC_ENC] THEN
  SPEC_TAC(`nf_ec_tcoord sqrt2_field (h10_pt n2)`,`t2:real#real`) THEN
  SPEC_TAC(`nf_ec_tcoord sqrt2_field (h10_pt n1)`,`t1:real#real`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; SWG_RING_POW_23; SQRT2_FIELD_CLAUSES;
              SQRT2I_FIELD_CLAUSES; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Two Diophantine sets: the test relation at the pair (O, h10_pt n) with    *)
(* one rational number, and the equation with a Y integral at 3. Each is     *)
(* given with its meaning at the tuples h10_enc n.                           *)
(* ------------------------------------------------------------------------- *)

let HDF_INT_TEST_DIOPHANTINE = prove
 (`?TS. diophantine rational_field TS /\
        !n b. rational b
              ==> (dio_join (h10_enc n) (\u:1. b) IN TS <=>
                   h10_test (NONE,h10_pt n) [b])`,
  EXISTS_TAC
   `{t:(h10coord+1)->real |
       (!v. rational(t v)) /\
       ?n1 n2. h10_ltuple(h10_enc(&0)) = h10_ltuple(h10_enc n1) /\
               h10_ltuple(\k. t(INL k)) = h10_ltuple(h10_enc n2) /\
               h10_test (h10_pt n1,h10_pt n2)
                        (MAP (\b. b t) [\t. t(INR one)])}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[H10_TEST_DIOPHANTINE; H10_LTUPLE_ENC_CODEFUN;
      H10_LTUPLE_CODEFUN; ALL; RING_POLYFUN_VAR];
    ASM_SIMP_TAC[IN_ELIM_THM; MAP; H10_LTUPLE_INJ; dio_join; ETA_AX;
      H10_ENC_INJ; FORALL_SUM_THM; H10_ENC_RATIONAL; RIGHT_EXISTS_AND_THM;
      UNWIND_THM1; H10_PT_CLAUSES]]);;

(* In the second set the values of t are quotients of two elements of L      *)
(* read off the tuples, so both sides of the equation are Diophantine        *)
(* functions of the tuples and of the two coordinates of Y.                  *)

let HDF_INT_EQUATION_DIOPHANTINE = prove
 (`?EQ. diophantine rational_field EQ /\
        !n1 n2 b.
           rational b
           ==> (dio_join (dio_join (h10_enc n1) (h10_enc n2)) (\u:1. b) IN
                EQ <=>
                ?y1 y2.
                   rat_pint 3 y1 /\ rat_pint 3 y2 /\
                   ring_sub sqrt2_field
                     (nf_ec_tcoord sqrt2_field (h10_pt n1))
                     (ring_mul sqrt2_field (b,&0)
                        (nf_ec_tcoord sqrt2_field (h10_pt n2))) =
                   ring_mul sqrt2_field
                     (ring_pow sqrt2_field
                        (nf_ec_tcoord sqrt2_field (h10_pt n2)) 2) (y1,y2))`,
  EXISTS_TAC
   `{t:((h10coord+h10coord)+1)->real |
      (!v. rational(t v)) /\
      ?y1 y2.
        rational y1 /\ rational y2 /\
        (\u:1. y1) IN {a:1->real | rat_pint 3 (a one)} /\
        (\u:1. y2) IN {a:1->real | rat_pint 3 (a one)} /\
        ring_sub sqrt2i_field
          (h10_ctc(h10_ltuple(\k. t(INL(INL k)))))
          (ring_mul sqrt2i_field ((t(INR one),&0),(&0,&0))
             (h10_ctc(h10_ltuple(\k. t(INL(INR k)))))) =
        ring_mul sqrt2i_field
          (ring_pow sqrt2i_field
             (h10_ctc(h10_ltuple(\k. t(INL(INR k))))) 2)
          ((y1,y2),(&0,&0))}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[h10_ltuple; h10_ctc] THEN
    HDC_TAC [RAT_PINT_3_DIOPHANTINE] [];
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; dio_join; ETA_AX; FORALL_SUM_THM;
                    H10_ENC_RATIONAL; HDF_INT_EQUATION] THEN
    MESON_TAC[RAT_PINT_RATIONAL]]);;

(* ------------------------------------------------------------------------- *)
(* The integer behind a point.                                               *)
(* ------------------------------------------------------------------------- *)

(* Linear arithmetic from the equations and inequalities between integers    *)
(* among the assumptions.                                                    *)

let HDF_INT_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    (is_eq c || is_binary "int_le" c) && type_of(lhand c) = `:int`))) THEN
  INT_ARITH_TAC;;

(* With LE, PW, MU the sets of Elliptic/diomodel.ml for the order, the       *)
(* powers of 3 and the products of the indices, ADG the graph of addition,   *)
(* and TS, EQ the two sets above, the relation R holds for b and a tuple p   *)
(* if there are tuples c0, cm, cn, e2, ..., e6 with                          *)
(*   c0, cm, cn the tuples of 0, m1, N3;   (p,e2,c0) in ADG;                 *)
(*   (cm,e3), (p,e3), (e2,e3) in LE;   (e3,e4) in PW;                        *)
(*   (e4,cn,e5), (p,e5,e6) in MU;   (e3,b) in TS;   (e6,e5,b) in EQ.         *)
(* For p the tuple of n these are the tuples of -n, of some m >= m1 with     *)
(* n <= m and -n <= m, of 3^m, 3^m N3 and n 3^m N3.                          *)

let H10_INT_DIOPHANTINE = prove
 (`!m0 m1 N3.
      ?R. diophantine rational_field R /\
          ((!n1 n2. h10_sq m0 (h10_pt n1,h10_pt n2) ==> n2 = n1 pow 2)
           ==> !b n. dio_join (\u:1. b) (h10_enc n) IN R
                     ==> h10_int m1 N3 b n) /\
          ((!n. h10_sq m0 (h10_pt n,h10_pt(n pow 2)))
           ==> !b n. h10_int m1 N3 b n
                     ==> dio_join (\u:1. b) (h10_enc n) IN R)`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `TS:((h10coord+1)->real)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ts"))
   HDF_INT_TEST_DIOPHANTINE THEN
  X_CHOOSE_THEN `EQ:(((h10coord+h10coord)+1)->real)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))
   HDF_INT_EQUATION_DIOPHANTINE THEN
  ASSUME_TAC(SPEC `m0:num` H10_PREMODEL) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `LE:((h10coord+h10coord)->real)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lesnd") (LABEL_TAC "lecmp"))) o
   MATCH_MP DIO_PREMODEL_LE) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `PW:((h10coord+h10coord)->real)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pwsnd") (LABEL_TAC "pwcmp"))) o
   SPEC `3` o MATCH_MP DIO_PREMODEL_EXP) THEN
  FIRST_ASSUM(X_CHOOSE_THEN
    `MU:(((h10coord+h10coord)+h10coord)->real)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "musnd") (LABEL_TAC "mucmp"))) o
   MATCH_MP DIO_PREMODEL_MUL) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SDM_PREMODEL) THEN
  EXISTS_TAC
   `{z:(1+h10coord)->real |
      (!v. z v IN ring_carrier rational_field) /\
      ?c0:h10coord->real. (!k. c0 k IN ring_carrier rational_field) /\
      ?cm:h10coord->real. (!k. cm k IN ring_carrier rational_field) /\
      ?cn:h10coord->real. (!k. cn k IN ring_carrier rational_field) /\
      ?e2:h10coord->real. (!k. e2 k IN ring_carrier rational_field) /\
      ?e3:h10coord->real. (!k. e3 k IN ring_carrier rational_field) /\
      ?e4:h10coord->real. (!k. e4 k IN ring_carrier rational_field) /\
      ?e5:h10coord->real. (!k. e5 k IN ring_carrier rational_field) /\
      ?e6:h10coord->real. (!k. e6 k IN ring_carrier rational_field) /\
      c0 = h10_enc(&0) /\ cm = h10_enc(&m1) /\ cn = h10_enc(&N3) /\
      dio_join (dio_join (\k. z(INR k)) e2) c0 IN ADG /\
      dio_join cm e3 IN LE /\
      dio_join (\k. z(INR k)) e3 IN LE /\
      dio_join e2 e3 IN LE /\
      dio_join e3 e4 IN PW /\
      dio_join (dio_join e4 cn) e5 IN MU /\
      dio_join (dio_join (\k. z(INR k)) e5) e6 IN MU /\
      dio_join e3 (\u. z(INL u)) IN TS /\
      dio_join (dio_join e6 e5) (\u. z(INL u)) IN
      (EQ:(((h10coord+h10coord)+1)->real)->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [SDM_DIOPH_TAC;
    DISCH_THEN(fun th ->
      let sub = MATCH_MP H10_SQ_SUBSET_SQUARES th in
      REMOVE_THEN "lesnd" (fun imp -> LABEL_TAC "le"
        (REWRITE_RULE sdm_pointwise (MATCH_MP imp sub))) THEN
      REMOVE_THEN "pwsnd" (fun imp -> LABEL_TAC "pw"
        (REWRITE_RULE sdm_pointwise (MATCH_MP imp sub))) THEN
      REMOVE_THEN "musnd" (fun imp -> LABEL_TAC "mu"
        (REWRITE_RULE sdm_pointwise (MATCH_MP imp sub)))) THEN
    REPEAT GEN_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; dio_join; ETA_AX] THEN STRIP_TAC THEN
    SUBGOAL_THEN `rational b` (fun rb ->
      ASSUME_TAC rb THEN
      REMOVE_THEN "ts" (ASSUME_TAC o C MATCH_MP rb) THEN
      REMOVE_THEN "eq" (ASSUME_TAC o C MATCH_MP rb))
    THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `INL one:1+h10coord`) THEN
      REWRITE_TAC[dio_join; IN_RATIONAL_FIELD];
      ALL_TAC] THEN
    REMOVE_THEN "pw" (fun th ->
      FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC o
        MATCH_MP th)) THEN
    REMOVE_THEN "le" (fun th ->
      REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th))) THEN
    REMOVE_THEN "mu" (fun th ->
      REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th))) THEN
    SDM_ELIM_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_binary "IN" o concl))) THEN
    ASM_REWRITE_TAC[h10_int] THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `k:num` THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_LE] THEN
    HDF_INT_TAC;
    DISCH_THEN(fun th ->
      let sub = MATCH_MP H10_SQUARES_SUBSET_SQ th in
      REMOVE_THEN "lecmp" (fun imp -> LABEL_TAC "le"
        (REWRITE_RULE sdm_pointwise (MATCH_MP imp sub))) THEN
      REMOVE_THEN "pwcmp" (fun imp -> LABEL_TAC "pw"
        (REWRITE_RULE sdm_pointwise (MATCH_MP imp sub))) THEN
      REMOVE_THEN "mucmp" (fun imp -> LABEL_TAC "mu"
        (REWRITE_RULE sdm_pointwise (MATCH_MP imp sub)))) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[h10_int] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun rb -> ASSUME_TAC rb THEN
                REMOVE_THEN "ts" (ASSUME_TAC o C MATCH_MP rb) THEN
                REMOVE_THEN "eq" (ASSUME_TAC o C MATCH_MP rb))
     (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FORALL_SUM_THM; dio_join; ETA_AX;
                    IN_RATIONAL_FIELD; H10_ENC_RATIONAL] THEN
    MAP_EVERY (fun t -> EXISTS_TAC t THEN ASM_REWRITE_TAC[H10_ENC_RATIONAL])
     [`h10_enc(&0)`; `h10_enc(&m1)`; `h10_enc(&N3)`; `h10_enc(--n)`;
      `h10_enc(&k)`; `h10_enc(&(3 EXP k))`; `h10_enc(&(3 EXP k * N3))`;
      `h10_enc(n * &(3 EXP k * N3))`] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`n:int`; `--n:int`] THEN INT_ARITH_TAC;
      ASM_SMT_TAC[INT_OF_NUM_LE];
      USE_THEN "le" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`n:int`; `&k:int`] THEN
      REWRITE_TAC[] THEN HDF_INT_TAC;
      USE_THEN "le" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`--n:int`; `&k:int`] THEN
      REWRITE_TAC[] THEN HDF_INT_TAC;
      USE_THEN "pw" MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN
      REWRITE_TAC[];
      ASM_SMT_TAC[INT_OF_NUM_MUL];
      ASM_SMT_TAC[];
      MAP_EVERY EXISTS_TAC [`y1:real`; `y2:real`] THEN
      ASM_REWRITE_TAC[]]]);;
