(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the two curves over L = Q(sqrt 2, i).     *)
(*                                                                           *)
(* The curve E: y^2 = x^3 - d^2 x with d = 75 - 53 sqrt 2 and its conjugate  *)
(* E': y^2 = x^3 - d'^2 x with d' = 75 + 53 sqrt 2 are curves over           *)
(* F = Q(sqrt 2) (Elliptic/h10curve.ml). The Diophantine definition of Z in  *)
(* Q of M. Bhargava and A. Burungale ("A Diophantine definition of Z in Q",  *)
(* arXiv 2611.16130) uses their points over L = F(i), the field              *)
(* sqrt2i_field of H10/lfield.ml, where both curves have complex             *)
(* multiplication by Z[i]. Here h10q_lcurve and h10q_lccurve are E and E'    *)
(* as curves over L, and h10q_liota is the change of variables               *)
(* (x,y) |-> (-x,i y).                                                       *)
(*                                                                           *)
(* - Both curves are nonsingular, their points over L form abelian groups,   *)
(*   and h10q_liota is an automorphism of each curve (H10Q_LCURVE_GROUP).    *)
(* - The points over F embed into the points over L (H10Q_LCURVE_EMBED).     *)
(* - iota = ec_cov_point sqrt2i_field h10q_liota is an automorphism of both  *)
(*   groups, iota(x,y) = (-x,i y), and iota o iota = -1 (H10Q_LCURVE_IOTA).  *)
(* - The automorphism sigma of L (sqrt 2 |-> -sqrt 2, i |-> i) maps the      *)
(*   points of E over L isomorphically onto those of E', and back; it        *)
(*   commutes with iota and with the action [m + n i]Q = [m]Q + [n]iota(Q)   *)
(*   of the Gaussian integers (ec_aut_comb of Elliptic/autcomb.ml), and on   *)
(*   the points over F it is the conjugation of F (H10Q_LCURVE_SIGMA).       *)
(* - A point of infinite order of E(F) is annihilated by no Gaussian         *)
(*   integer other than 0 (H10Q_LCURVE_COMB_EQ_NONE).                        *)
(* - At a prime P of L whose residue characteristic is neither 2 nor 7 the   *)
(*   elements i, d, d', the coefficients -d^2, -d'^2 and the discriminants   *)
(*   of both curves are units (SQRT2I_GOOD_REDUCTION).                       *)
(* - The reduced curves are y^2 = x^3 + a x and y^2 = x^3 + l^2 a x, where   *)
(*   a = -d^2 and l = d' / d modulo P; the residue of i is a square root of  *)
(*   -1, and l is a square in the residue field if and only if 7 = d d' is   *)
(*   (SQRT2I_REDUCED_COEFFS). So the reductions of E and E' are quadratic    *)
(*   twists of each other at the primes where 7 is not a square.             *)
(*                                                                           *)
(* Three lemmas are general: a monomorphism of fields induces a              *)
(* monomorphism of the groups of points of a nonsingular curve, which        *)
(* preserves the order of a point (LCV_EC_MAP_MONOMORPHISM,                  *)
(* LCV_EC_MAP_ZPOW_EQ_NONE), and in a field D2 / D1 is a square if and only  *)
(* if D1 D2 is (LCV_SQUARE_RATIO).                                           *)
(*                                                                           *)
(* Reference for the curves: Silverman, "The Arithmetic of Elliptic          *)
(* Curves", III.10 (automorphisms) and VII.2 (reduction).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 28 theorems of this file are kept.  *)

(* Elliptic/h10nonstd.ml: the curves over F, and with it the field F and its *)
(* integers (Elliptic/h10curve.ml), the maps of points induced by maps of    *)
(* fields (Elliptic/ecmorph.ml) and reduction at a prime of a number field   *)
(* (Elliptic/nfreduce.ml). Elliptic/autcomb.ml: the action of the Gaussian   *)
(* integers. H10/lfield.ml: the field L.                                     *)

needs "Elliptic/h10nonstd.ml";;
needs "Elliptic/autcomb.ml";;
needs "H10/lfield.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The curves E and E' over L, and the change of variables iota.             *)
(* ------------------------------------------------------------------------- *)

let h10q_lcurve = new_definition
 `h10q_lcurve =
        (sqrt2i_field,((&0,&0),(&0,&0)),((&0,&0),(&0,&0)),((&0,&0),(&0,&0)),
         ((-- &11243,&7950),(&0,&0)),((&0,&0),(&0,&0)))`;;

let h10q_lccurve = new_definition
 `h10q_lccurve =
        (sqrt2i_field,((&0,&0),(&0,&0)),((&0,&0),(&0,&0)),((&0,&0),(&0,&0)),
         ((-- &11243,-- &7950),(&0,&0)),((&0,&0),(&0,&0)))`;;

let h10q_liota = new_definition
 `h10q_liota =
        (((&0,&0),(&1,&0)),((&0,&0),(&0,&0)),((&0,&0),(&0,&0)),
         ((&0,&0),(&0,&0)))`;;

(* ------------------------------------------------------------------------- *)
(* Coefficients and discriminants: those of the curves over F, embedded.     *)
(* ------------------------------------------------------------------------- *)

let LCV_RING_0 = prove
 (`ring_0 sqrt2i_field = ((&0,&0),(&0,&0))`,
  REWRITE_TAC[SQRT2I_FIELD_CLAUSES]);;

let LCV_CARRIER = prove
 (`((&0,&0),(&0,&0)) IN ring_carrier sqrt2i_field /\
   ((&0,&0),(&1,&0)) IN ring_carrier sqrt2i_field /\
   ((-- &11243,&7950),(&0,&0)) IN ring_carrier sqrt2i_field /\
   ((-- &11243,-- &7950),(&0,&0)) IN ring_carrier sqrt2i_field`,
  SIMP_TAC[SQRT2I_FIELD_CLAUSES; RATIONAL_CLOSED]);;

let LCV_DISC = prove
 (`ec_disc h10q_lcurve =
   ((&363819917498048,-- &257259530793600),(&0,&0)) /\
   ec_disc h10q_lccurve =
   ((&363819917498048,&257259530793600),(&0,&0))`,
  REWRITE_TAC[h10q_lcurve; h10q_lccurve] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`sqrt2_field`; `sqrt2i_field`; `\x:real#real. (x,(&0:real,&0:real))`;
      `(&0,&0):real#real`; `(&0,&0):real#real`; `(&0,&0):real#real`;
      `(-- &11243,&7950):real#real`; `(&0,&0):real#real`] EC_DISC_MAP);
    MP_TAC(ISPECL
     [`sqrt2_field`; `sqrt2i_field`; `\x:real#real. (x,(&0:real,&0:real))`;
      `(&0,&0):real#real`; `(&0,&0):real#real`; `(&0,&0):real#real`;
      `(-- &11243,-- &7950):real#real`; `(&0,&0):real#real`]
     EC_DISC_MAP)] THEN
  ASM_SMT_TAC[SWG_CARRIER; SWG_DISC; SQRT2I_EMBED; ring_monomorphism]);;

let LCV_DISC_NONZERO = prove
 (`~(ec_disc h10q_lcurve = ring_0 sqrt2i_field) /\
   ~(ec_disc h10q_lccurve = ring_0 sqrt2i_field)`,
  REWRITE_TAC[LCV_DISC; LCV_RING_0; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The groups of points over L; iota is an automorphism of both curves.      *)
(* ------------------------------------------------------------------------- *)

let H10Q_LCURVE_GROUP = prove
 (`~(ec_disc h10q_lcurve = ring_0 sqrt2i_field) /\
   ~(ec_disc h10q_lccurve = ring_0 sqrt2i_field) /\
   abelian_group(ec_group h10q_lcurve) /\
   abelian_group(ec_group h10q_lccurve) /\
   group_carrier(ec_group h10q_lcurve) = ec_curve h10q_lcurve /\
   group_carrier(ec_group h10q_lccurve) = ec_curve h10q_lccurve /\
   group_id(ec_group h10q_lcurve) = NONE /\
   group_id(ec_group h10q_lccurve) = NONE /\
   group_inv(ec_group h10q_lcurve) = ec_neg h10q_lcurve /\
   group_inv(ec_group h10q_lccurve) = ec_neg h10q_lccurve /\
   group_mul(ec_group h10q_lcurve) = ec_add h10q_lcurve /\
   group_mul(ec_group h10q_lccurve) = ec_add h10q_lccurve /\
   h10q_liota IN ec_aut h10q_lcurve /\
   h10q_liota IN ec_aut h10q_lccurve`,
  ASM_SMT_TAC[LCV_DISC_NONZERO; SWC_EC_GROUP; ec_nonsingular; h10q_lcurve;
    h10q_lccurve; SQRT2I_FIELD_NUMBER_FIELD; LCV_CARRIER; EC_AUT_SQRT_MINUS1;
    SQRT2I_I; LCV_RING_0; h10q_liota]);;

(* ------------------------------------------------------------------------- *)
(* A monomorphism of fields induces a monomorphism of the groups of points   *)
(* of a nonsingular curve, and [n]Q = O if and only if [n]h(Q) = O.          *)
(* ------------------------------------------------------------------------- *)

let LCV_EC_MAP_MONOMORPHISM = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        field k /\ field k' /\ ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> group_monomorphism(ec_group(k,a1,a2,a3,a4,a6),
                               ec_group(k',h a1,h a2,h a3,h a4,h a6))
                              (ec_map h)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[group_monomorphism;
    EC_MAP_GROUP_HOMOMORPHISM; EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
  UNDISCH_TAC `ring_monomorphism(k,k') (h:A->B)` THEN
  REWRITE_TAC[IN; FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
              option_DISTINCT; option_INJ; PAIR_EQ; ring_monomorphism] THEN
  MESON_TAC[]);;

let LCV_EC_MAP_ZPOW_EQ_NONE = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 Q (n:int).
        field k /\ field k' /\ ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        Q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> (group_zpow (ec_group(k',h a1,h a2,h a3,h a4,h a6))
                        (ec_map h Q) n = NONE <=>
             group_zpow (ec_group(k,a1,a2,a3,a4,a6)) Q n = NONE)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_ZPOW; SWG_EC_MAP_EQ_NONE]);;

(* ------------------------------------------------------------------------- *)
(* The points over F among the points over L.                                *)
(* ------------------------------------------------------------------------- *)

let H10Q_LCURVE_EMBED = prove
 (`group_monomorphism (ec_group h10q_curve,ec_group h10q_lcurve)
                      (ec_map (\x. (x,(&0,&0)))) /\
   group_monomorphism (ec_group h10q_ccurve,ec_group h10q_lccurve)
                      (ec_map (\x. (x,(&0,&0))))`,
  REWRITE_TAC[h10q_curve; h10q_ccurve; h10q_lcurve; h10q_lccurve] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`sqrt2_field`; `sqrt2i_field`; `\x:real#real. (x,(&0:real,&0:real))`;
      `(&0,&0):real#real`; `(&0,&0):real#real`; `(&0,&0):real#real`;
      `(-- &11243,&7950):real#real`; `(&0,&0):real#real`]
     LCV_EC_MAP_MONOMORPHISM);
    MP_TAC(ISPECL
     [`sqrt2_field`; `sqrt2i_field`; `\x:real#real. (x,(&0:real,&0:real))`;
      `(&0,&0):real#real`; `(&0,&0):real#real`; `(&0,&0):real#real`;
      `(-- &11243,-- &7950):real#real`; `(&0,&0):real#real`]
     LCV_EC_MAP_MONOMORPHISM)] THEN
  REWRITE_TAC[SQRT2_FIELD_NUMBER_FIELD; SQRT2I_FIELD_NUMBER_FIELD;
              SQRT2I_EMBED; SWG_CARRIER; SWG_DISC_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* The automorphism iota(x,y) = (-x,i y) of the two groups.                  *)
(* ------------------------------------------------------------------------- *)

let H10Q_LCURVE_IOTA = prove
 (`group_automorphism (ec_group h10q_lcurve)
                      (ec_cov_point sqrt2i_field h10q_liota) /\
   group_automorphism (ec_group h10q_lccurve)
                      (ec_cov_point sqrt2i_field h10q_liota) /\
   ec_cov_point sqrt2i_field h10q_liota NONE = NONE /\
   (!x y. x IN ring_carrier sqrt2i_field /\ y IN ring_carrier sqrt2i_field
          ==> ec_cov_point sqrt2i_field h10q_liota (SOME(x,y)) =
              SOME(ring_neg sqrt2i_field x,
                   ring_mul sqrt2i_field ((&0,&0),(&1,&0)) y)) /\
   (!Q. ec_curve h10q_lcurve Q
        ==> ec_cov_point sqrt2i_field h10q_liota
              (ec_cov_point sqrt2i_field h10q_liota Q) =
            ec_neg h10q_lcurve Q) /\
   (!Q. ec_curve h10q_lccurve Q
        ==> ec_cov_point sqrt2i_field h10q_liota
              (ec_cov_point sqrt2i_field h10q_liota Q) =
            ec_neg h10q_lccurve Q)`,
  ASM_SMT_TAC[EC_COV_POINT_SQRT_MINUS1; SQRT2I_FIELD_NUMBER_FIELD; LCV_CARRIER;
    SQRT2I_I; LCV_RING_0; h10q_lcurve; h10q_lccurve; h10q_liota;
    H10Q_LCURVE_GROUP; IN; ec_cov_point; SAU_COV_POINT_I]);;

(* ------------------------------------------------------------------------- *)
(* The automorphism sigma of L exchanges the two curves.                     *)
(* ------------------------------------------------------------------------- *)

let LCV_SIGMA_MONO = prove
 (`ring_monomorphism(sqrt2i_field,sqrt2i_field) sqrt2i_sigma`,
  MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
  REWRITE_TAC[GSYM ring_automorphism; SQRT2I_SIGMA]);;

let LCV_SIGMA_COEFFS = prove
 (`sqrt2i_sigma ((&0,&0),(&0,&0)) = ((&0,&0),(&0,&0)) /\
   sqrt2i_sigma ((&0,&0),(&1,&0)) = ((&0,&0),(&1,&0)) /\
   sqrt2i_sigma ((-- &11243,&7950),(&0,&0)) =
   ((-- &11243,-- &7950),(&0,&0)) /\
   sqrt2i_sigma ((-- &11243,-- &7950),(&0,&0)) =
   ((-- &11243,&7950),(&0,&0))`,
  REWRITE_TAC[LFD_SIGMA; REAL_NEG_NEG; REAL_NEG_0]);;

let LCV_SIGMA_HOM = prove
 (`group_homomorphism (ec_group h10q_lcurve,ec_group h10q_lccurve)
                      (ec_map sqrt2i_sigma) /\
   group_homomorphism (ec_group h10q_lccurve,ec_group h10q_lcurve)
                      (ec_map sqrt2i_sigma)`,
  ASM_SMT_TAC[EC_MAP_GROUP_HOMOMORPHISM; LCV_SIGMA_COEFFS; h10q_lcurve;
    h10q_lccurve; SQRT2I_FIELD_NUMBER_FIELD; LCV_SIGMA_MONO; LCV_CARRIER;
    LCV_DISC_NONZERO]);;

let H10Q_LCURVE_SIGMA = prove
 (`group_isomorphism (ec_group h10q_lcurve,ec_group h10q_lccurve)
                     (ec_map sqrt2i_sigma) /\
   group_isomorphism (ec_group h10q_lccurve,ec_group h10q_lcurve)
                     (ec_map sqrt2i_sigma) /\
   (!Q. ec_map sqrt2i_sigma (ec_map sqrt2i_sigma Q) = Q) /\
   (!Q. ec_curve h10q_lcurve Q
        ==> ec_map sqrt2i_sigma (ec_cov_point sqrt2i_field h10q_liota Q) =
            ec_cov_point sqrt2i_field h10q_liota
              (ec_map sqrt2i_sigma Q)) /\
   (!Q. ec_map sqrt2i_sigma (ec_map (\x. (x,(&0,&0))) Q) =
        ec_map (\x. (x,(&0,&0))) (ec_map sqrt2_conj Q)) /\
   (!Q (m:int) (n:int).
        ec_curve h10q_lcurve Q
        ==> ec_map sqrt2i_sigma
              (ec_aut_comb h10q_lcurve h10q_liota (m,n) Q) =
            ec_aut_comb h10q_lccurve h10q_liota (m,n)
              (ec_map sqrt2i_sigma Q))`,
  SUBGOAL_THEN `!Q. ec_map sqrt2i_sigma (ec_map sqrt2i_sigma Q) = Q`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; LFD_SIGMA;
                REAL_NEG_NEG];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM; group_isomorphisms;
      LCV_SIGMA_HOM];
    ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM; group_isomorphisms;
      LCV_SIGMA_HOM];
    MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[CONJUNCT1 ec_map; H10Q_LCURVE_IOTA] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    ASM_SMT_TAC[h10q_lcurve; ec_curve; SAU_EC_MAP_COV_POINT; LCV_SIGMA_COEFFS;
      SQRT2I_FIELD_NUMBER_FIELD; LCV_CARRIER; h10q_liota; ec_map;
      LCV_SIGMA_MONO; ring_monomorphism];
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; LFD_SIGMA;
                sqrt2_conj; REAL_NEG_0];
    ASM_SMT_TAC[EC_AUT_COMB_MAP; LCV_SIGMA_COEFFS; h10q_lcurve; h10q_lccurve;
      h10q_liota; SQRT2I_FIELD_NUMBER_FIELD; LCV_SIGMA_MONO; LCV_CARRIER;
      H10Q_LCURVE_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian integers act without torsion on a point of infinite order    *)
(* of E(F): its multiples in E(L) are those in E(F), and c Q = O gives       *)
(* (m^2 + n^2) Q = O for c = m + n i.                                        *)
(* ------------------------------------------------------------------------- *)

let H10Q_LCURVE_COMB_EQ_NONE = prove
 (`!Q (m:int) (n:int).
        Q IN group_carrier(ec_group h10q_curve) /\
        (!j. ~(j = &0)
             ==> ~(group_zpow (ec_group h10q_curve) Q j = NONE)) /\
        ec_aut_comb h10q_lcurve h10q_liota (m,n)
          (ec_map (\x. (x,(&0,&0))) Q) = NONE
        ==> m = &0 /\ n = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`sqrt2i_field`; `((-- &11243,&7950),(&0,&0)):(real#real)#(real#real)`;
    `((&0,&0),(&1,&0)):(real#real)#(real#real)`; `m:int`; `n:int`;
    `ec_map (\x:real#real. (x,(&0:real,&0:real))) Q`]
   EC_AUT_COMB_EQ_NONE) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD; LCV_CARRIER; SQRT2I_I; LCV_RING_0;
    GSYM h10q_lcurve; GSYM h10q_liota] THEN CONJ_TAC THENL
   [MP_TAC(CONJUNCT1 H10Q_LCURVE_EMBED) THEN
    ASM_SIMP_TAC[group_monomorphism; group_homomorphism; SUBSET;
      FORALL_IN_IMAGE];
    X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`sqrt2_field`; `sqrt2i_field`; `\x:real#real. (x,(&0:real,&0:real))`;
      `(&0,&0):real#real`; `(&0,&0):real#real`; `(&0,&0):real#real`;
      `(-- &11243,&7950):real#real`; `(&0,&0):real#real`;
      `Q:((real#real)#(real#real))option`; `j:int`]
     LCV_EC_MAP_ZPOW_EQ_NONE) THEN
    ASM_SMT_TAC[SQRT2_FIELD_NUMBER_FIELD; SQRT2I_FIELD_NUMBER_FIELD;
      SQRT2I_EMBED; SWG_CARRIER; SWG_DISC_NONZERO; h10q_curve; h10q_lcurve]]);;

(* ------------------------------------------------------------------------- *)
(* Good reduction outside 2 and 7. The elements i, d, d', the coefficients   *)
(* a = -d^2, a' = -d'^2 and the two discriminants are integers of L, with    *)
(* i (-i) = 1, d d' = 7, a a' = 49, and the product of the discriminants is  *)
(* 2^12 7^6; so each of them is a unit at a prime that does not contain the  *)
(* product.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LCV_EMBED_INTEGER = prove
 (`!x. x IN ring_carrier(ring_of_integers sqrt2_field)
       ==> (x,(&0,&0)) IN ring_carrier(ring_of_integers sqrt2i_field)`,
  ASM_SMT_TAC[SQRT2I_EMBED; NFV_INTEGERS]);;

let LCV_INTEGERS = prove
 (`((&0,&0),(&0,&0)) IN ring_carrier(ring_of_integers sqrt2i_field) /\
   ((&0,&0),(&1,&0)) IN ring_carrier(ring_of_integers sqrt2i_field) /\
   ((&0,&0),(-- &1,&0)) IN ring_carrier(ring_of_integers sqrt2i_field) /\
   ((&75,-- &53),(&0,&0)) IN ring_carrier(ring_of_integers sqrt2i_field) /\
   ((&75,&53),(&0,&0)) IN ring_carrier(ring_of_integers sqrt2i_field) /\
   ((-- &11243,&7950),(&0,&0)) IN
   ring_carrier(ring_of_integers sqrt2i_field) /\
   ((-- &11243,-- &7950),(&0,&0)) IN
   ring_carrier(ring_of_integers sqrt2i_field) /\
   ec_disc h10q_lcurve IN ring_carrier(ring_of_integers sqrt2i_field) /\
   ec_disc h10q_lccurve IN ring_carrier(ring_of_integers sqrt2i_field)`,
  SIMP_TAC[LCV_DISC; SQRT2I_I; LCV_EMBED_INTEGER; SWG_INTEGERS;
    SWP_D_CARRIER] THEN
  MP_TAC(SPEC `((&0,&0),(&1,&0)):(real#real)#(real#real)`
   (el 3 (CONJUNCTS(ISPEC `sqrt2i_field` NFV_INTEGERS)))) THEN
  REWRITE_TAC[SQRT2I_I; SQRT2I_FIELD_CLAUSES; REAL_NEG_0]);;

let LCV_PRODUCTS = prove
 (`ring_mul sqrt2i_field ((&0,&0),(&1,&0)) ((&0,&0),(-- &1,&0)) =
   ring_of_num sqrt2i_field 1 /\
   ring_mul sqrt2i_field ((&75,-- &53),(&0,&0)) ((&75,&53),(&0,&0)) =
   ring_of_num sqrt2i_field 7 /\
   ring_mul sqrt2i_field ((-- &11243,&7950),(&0,&0))
                         ((-- &11243,-- &7950),(&0,&0)) =
   ring_of_num sqrt2i_field 49 /\
   ring_mul sqrt2i_field (ec_disc h10q_lcurve) (ec_disc h10q_lccurve) =
   ring_of_num sqrt2i_field 481890304`,
  REWRITE_TAC[LCV_DISC; SQRT2I_FIELD_CLAUSES; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let LCV_PRIME_NDIVIDES = prove
 (`!p. prime p
       ==> ~(p divides 1) /\
           (~(p = 7) ==> ~(p divides 7) /\ ~(p divides 49)) /\
           (~(p = 2) /\ ~(p = 7) ==> ~(p divides 481890304))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1];
    DISCH_TAC THEN SUBST1_TAC(SYM(NUM_REDUCE_CONV `7 EXP 2`)) THEN
    ASM_SIMP_TAC[PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME;
                 EQT_ELIM(PRIME_CONV `prime 7`)] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ASM_SIMP_TAC[SWG_PRIME_NDIVIDES]]);;

let LCV_PINT = prove
 (`!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
       ~(P = {ring_0 sqrt2i_field})
       ==> nf_pint sqrt2i_field P ((&0,&0),(&0,&0)) /\
           nf_pint sqrt2i_field P ((&0,&0),(&1,&0)) /\
           nf_pint sqrt2i_field P ((&75,-- &53),(&0,&0)) /\
           nf_pint sqrt2i_field P ((&75,&53),(&0,&0)) /\
           nf_pint sqrt2i_field P ((-- &11243,&7950),(&0,&0)) /\
           nf_pint sqrt2i_field P ((-- &11243,-- &7950),(&0,&0))`,
  ASM_SMT_TAC[NF_PINT_INTEGER; SQRT2I_FIELD_NUMBER_FIELD; LCV_INTEGERS]);;

let LCV_UNITS = prove
 (`!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
       ~(P = {ring_0 sqrt2i_field})
       ==> ~nf_pmult sqrt2i_field P 1 ((&0,&0),(&1,&0)) /\
           (~(ring_char(nf_residue_field sqrt2i_field P) = 7)
            ==> ~nf_pmult sqrt2i_field P 1 ((&75,-- &53),(&0,&0)) /\
                ~nf_pmult sqrt2i_field P 1 ((&75,&53),(&0,&0)) /\
                ~nf_pmult sqrt2i_field P 1 ((-- &11243,&7950),(&0,&0)) /\
                ~nf_pmult sqrt2i_field P 1 ((-- &11243,-- &7950),(&0,&0))) /\
           (~(ring_char(nf_residue_field sqrt2i_field P) = 2) /\
            ~(ring_char(nf_residue_field sqrt2i_field P) = 7)
            ==> ~nf_pmult sqrt2i_field P 1 (ec_disc h10q_lcurve) /\
                ~nf_pmult sqrt2i_field P 1 (ec_disc h10q_lccurve))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`]
    NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LCV_PRIME_NDIVIDES o CONJUNCT1) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`]
    SWG_PMULT_NORM) THEN
  ASM_SMT_TAC[SQRT2I_FIELD_NUMBER_FIELD; LCV_INTEGERS; LCV_PRODUCTS]);;

let SQRT2I_GOOD_REDUCTION = prove
 (`!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
       ~(P = {ring_0 sqrt2i_field}) /\
       ~(ring_char(nf_residue_field sqrt2i_field P) = 2) /\
       ~(ring_char(nf_residue_field sqrt2i_field P) = 7)
       ==> nf_pint sqrt2i_field P ((&0,&0),(&0,&0)) /\
           nf_pint sqrt2i_field P ((&0,&0),(&1,&0)) /\
           ~nf_pmult sqrt2i_field P 1 ((&0,&0),(&1,&0)) /\
           nf_pint sqrt2i_field P ((&75,-- &53),(&0,&0)) /\
           ~nf_pmult sqrt2i_field P 1 ((&75,-- &53),(&0,&0)) /\
           nf_pint sqrt2i_field P ((&75,&53),(&0,&0)) /\
           ~nf_pmult sqrt2i_field P 1 ((&75,&53),(&0,&0)) /\
           nf_pint sqrt2i_field P ((-- &11243,&7950),(&0,&0)) /\
           ~nf_pmult sqrt2i_field P 1 ((-- &11243,&7950),(&0,&0)) /\
           nf_pint sqrt2i_field P ((-- &11243,-- &7950),(&0,&0)) /\
           ~nf_pmult sqrt2i_field P 1 ((-- &11243,-- &7950),(&0,&0)) /\
           ~nf_pmult sqrt2i_field P 1 (ec_disc h10q_lcurve) /\
           ~nf_pmult sqrt2i_field P 1 (ec_disc h10q_lccurve)`,
  ASM_SMT_TAC[LCV_UNITS; LCV_PINT]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the reduced curves. In a field, for D1 nonzero,       *)
(* -D2^2 = (D2 / D1)^2 (-D1^2), and D2 / D1 is a square if and only if       *)
(* D1 D2 is.                                                                 *)
(* ------------------------------------------------------------------------- *)

let LCV_SQUARE_RATIO = prove
 (`!(f:A ring) D1 D2.
        field f /\ D1 IN ring_carrier f /\ D2 IN ring_carrier f /\
        ~(D1 = ring_0 f)
        ==> ring_neg f (ring_pow f D2 2) =
            ring_mul f (ring_pow f (ring_div f D2 D1) 2)
                       (ring_neg f (ring_pow f D1 2)) /\
            ((?y. y IN ring_carrier f /\
                  ring_pow f y 2 = ring_div f D2 D1) <=>
             (?y. y IN ring_carrier f /\
                  ring_pow f y 2 = ring_mul f D1 D2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`f:A ring`; `D1:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv f D1 IN ring_carrier (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f D1:A`,`v:A`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [RING_TAC;
    EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_mul f D1 y:A`; EXISTS_TAC `ring_mul f v y:A`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN RING_TAC]);;

let LCV_COEFF_SQUARES = prove
 (`((-- &11243,&7950),(&0,&0)) =
   ring_neg sqrt2i_field
     (ring_pow sqrt2i_field ((&75,-- &53),(&0,&0)) 2) /\
   ((-- &11243,-- &7950),(&0,&0)) =
   ring_neg sqrt2i_field
     (ring_pow sqrt2i_field ((&75,&53),(&0,&0)) 2)`,
  REWRITE_TAC[SWG_RING_POW_23; SQRT2I_FIELD_CLAUSES; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let SQRT2I_REDUCED_COEFFS = prove
 (`!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
       ~(P = {ring_0 sqrt2i_field}) /\
       ~(ring_char(nf_residue_field sqrt2i_field P) = 7)
       ==> nf_residue sqrt2i_field P ((&0,&0),(&0,&0)) =
           ring_0(nf_residue_field sqrt2i_field P) /\
           nf_residue sqrt2i_field P ((&0,&0),(&1,&0)) IN
           ring_carrier(nf_residue_field sqrt2i_field P) /\
           ring_pow (nf_residue_field sqrt2i_field P)
             (nf_residue sqrt2i_field P ((&0,&0),(&1,&0))) 2 =
           ring_neg (nf_residue_field sqrt2i_field P)
             (ring_1(nf_residue_field sqrt2i_field P)) /\
           nf_residue sqrt2i_field P ((&75,-- &53),(&0,&0)) IN
           ring_carrier(nf_residue_field sqrt2i_field P) /\
           nf_residue sqrt2i_field P ((&75,&53),(&0,&0)) IN
           ring_carrier(nf_residue_field sqrt2i_field P) /\
           ring_mul (nf_residue_field sqrt2i_field P)
             (nf_residue sqrt2i_field P ((&75,-- &53),(&0,&0)))
             (nf_residue sqrt2i_field P ((&75,&53),(&0,&0))) =
           ring_of_num (nf_residue_field sqrt2i_field P) 7 /\
           nf_residue sqrt2i_field P ((-- &11243,&7950),(&0,&0)) =
           ring_neg (nf_residue_field sqrt2i_field P)
             (ring_pow (nf_residue_field sqrt2i_field P)
                (nf_residue sqrt2i_field P ((&75,-- &53),(&0,&0))) 2) /\
           nf_residue sqrt2i_field P ((-- &11243,-- &7950),(&0,&0)) =
           ring_neg (nf_residue_field sqrt2i_field P)
             (ring_pow (nf_residue_field sqrt2i_field P)
                (nf_residue sqrt2i_field P ((&75,&53),(&0,&0))) 2) /\
           ~(nf_residue sqrt2i_field P ((-- &11243,&7950),(&0,&0)) =
             ring_0(nf_residue_field sqrt2i_field P)) /\
           nf_residue sqrt2i_field P ((-- &11243,-- &7950),(&0,&0)) =
           ring_mul (nf_residue_field sqrt2i_field P)
             (ring_pow (nf_residue_field sqrt2i_field P)
                (ring_div (nf_residue_field sqrt2i_field P)
                   (nf_residue sqrt2i_field P ((&75,&53),(&0,&0)))
                   (nf_residue sqrt2i_field P ((&75,-- &53),(&0,&0)))) 2)
             (nf_residue sqrt2i_field P ((-- &11243,&7950),(&0,&0))) /\
           ((?y. y IN ring_carrier(nf_residue_field sqrt2i_field P) /\
                 ring_pow (nf_residue_field sqrt2i_field P) y 2 =
                 ring_div (nf_residue_field sqrt2i_field P)
                   (nf_residue sqrt2i_field P ((&75,&53),(&0,&0)))
                   (nf_residue sqrt2i_field P ((&75,-- &53),(&0,&0)))) <=>
            (?y. y IN ring_carrier(nf_residue_field sqrt2i_field P) /\
                 ring_pow (nf_residue_field sqrt2i_field P) y 2 =
                 ring_of_num (nf_residue_field sqrt2i_field P) 7))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LCV_PINT) THEN
  MP_TAC(SPEC_ALL LCV_UNITS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`]
    NF_RESIDUE_FIELD) THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`]
    NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 7 (CONJUNCTS th))) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `nf_residue sqrt2i_field P ((&0,&0),(&0,&0)) =
    ring_0(nf_residue_field sqrt2i_field P) /\
    nf_residue sqrt2i_field P ((&0,&0),(&1,&0)) IN
    ring_carrier(nf_residue_field sqrt2i_field P) /\
    ring_pow (nf_residue_field sqrt2i_field P)
      (nf_residue sqrt2i_field P ((&0,&0),(&1,&0))) 2 =
    ring_neg (nf_residue_field sqrt2i_field P)
      (ring_1(nf_residue_field sqrt2i_field P)) /\
    nf_residue sqrt2i_field P ((&75,-- &53),(&0,&0)) IN
    ring_carrier(nf_residue_field sqrt2i_field P) /\
    nf_residue sqrt2i_field P ((&75,&53),(&0,&0)) IN
    ring_carrier(nf_residue_field sqrt2i_field P) /\
    ring_mul (nf_residue_field sqrt2i_field P)
      (nf_residue sqrt2i_field P ((&75,-- &53),(&0,&0)))
      (nf_residue sqrt2i_field P ((&75,&53),(&0,&0))) =
    ring_of_num (nf_residue_field sqrt2i_field P) 7 /\
    nf_residue sqrt2i_field P ((-- &11243,&7950),(&0,&0)) =
    ring_neg (nf_residue_field sqrt2i_field P)
      (ring_pow (nf_residue_field sqrt2i_field P)
         (nf_residue sqrt2i_field P ((&75,-- &53),(&0,&0))) 2) /\
    nf_residue sqrt2i_field P ((-- &11243,-- &7950),(&0,&0)) =
    ring_neg (nf_residue_field sqrt2i_field P)
      (ring_pow (nf_residue_field sqrt2i_field P)
         (nf_residue sqrt2i_field P ((&75,&53),(&0,&0))) 2) /\
    ~(nf_residue sqrt2i_field P ((&75,-- &53),(&0,&0)) =
      ring_0(nf_residue_field sqrt2i_field P)) /\
    ~(nf_residue sqrt2i_field P ((-- &11243,&7950),(&0,&0)) =
      ring_0(nf_residue_field sqrt2i_field P))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[NF_RESIDUE_0; SQRT2I_FIELD_NUMBER_FIELD; LCV_RING_0];
      ASM_SIMP_TAC[NF_RESIDUE; SQRT2I_FIELD_NUMBER_FIELD];
      ASM_SIMP_TAC[GSYM NF_RESIDUE_POW; SQRT2I_FIELD_NUMBER_FIELD;
                   SQRT2I_I; NF_RESIDUE_NEG; NF_RESIDUE_1];
      ASM_SIMP_TAC[NF_RESIDUE; SQRT2I_FIELD_NUMBER_FIELD];
      ASM_SIMP_TAC[NF_RESIDUE; SQRT2I_FIELD_NUMBER_FIELD];
      ASM_SIMP_TAC[GSYM NF_RESIDUE_MUL; SQRT2I_FIELD_NUMBER_FIELD;
                   LCV_PRODUCTS; NF_RESIDUE_NUM];
      ASM_SMT_TAC[LCV_COEFF_SQUARES; NF_RESIDUE_NEG; NF_RESIDUE_POW;
        SQRT2I_FIELD_NUMBER_FIELD];
      ASM_SMT_TAC[LCV_COEFF_SQUARES; NF_RESIDUE_NEG; NF_RESIDUE_POW;
        SQRT2I_FIELD_NUMBER_FIELD];
      ASM_SIMP_TAC[NF_RESIDUE_EQ_0; SQRT2I_FIELD_NUMBER_FIELD];
      ASM_SIMP_TAC[NF_RESIDUE_EQ_0; SQRT2I_FIELD_NUMBER_FIELD]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LCV_SQUARE_RATIO]);;
