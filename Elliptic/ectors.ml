(* ========================================================================= *)
(* Values of functions at the points of an elliptic curve, and the           *)
(* specialization of points of E(L).                                         *)
(*                                                                           *)
(* For an affine point P of E over a field F and z in the function field     *)
(* L = F(E), ec_fat E P z c says that z is regular at P with value c: z =    *)
(* g/h with g, h in the coordinate ring, h(P) <> 0 and c = g(P)/h(P). The    *)
(* value is a ring homomorphism on the regular functions, and an element of  *)
(* L is regular at all but finitely many points and, if nonzero, vanishes at *)
(* only finitely many of them (EC_FREG_COFINITE, EC_FAT_ZERO_FINITE). A      *)
(* point of E(L) specializes coordinatewise (ec_fspec). Outside finitely     *)
(* many points this commutes with the group law (EC_FSPEC_ADD).              *)
(* ========================================================================= *)
(* Pruned for this repository: 61 of the 103 theorems of this file are kept. *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecend.ml";;
needs "Elliptic/canheight.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectors_iface = !the_interface;;
let ellport_ectors_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field L, removed at the    *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* Values of functions at affine points. ec_fat E (x0,y0) z c: z = g/h with  *)
(* g, h in the coordinate ring, h(x0,y0) <> 0 and c = g(x0,y0)/h(x0,y0).     *)
(* ------------------------------------------------------------------------- *)

let ec_fat = define
 `ec_fat(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x0:A,y0:A) (z:ecL) (c:A) <=>
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ?g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
              h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
              ~(ec_eval f (x0,y0) h = ring_0 f) /\
              ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                       (ec_fembed(f,a1,a2,a3,a4,a6) h) =
              ec_fembed(f,a1,a2,a3,a4,a6) g /\
              c = ring_div f (ec_eval f (x0,y0) g) (ec_eval f (x0,y0) h)`;;

let ec_freg = define
 `ec_freg(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x0:A,y0:A) (z:ecL) <=>
        ?c. ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c`;;

let ec_fval = define
 `ec_fval(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x0:A,y0:A) (z:ecL) =
        @c. ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c`;;

(* ------------------------------------------------------------------------- *)
(* Abstract form: z in L has value c in K with respect to i:R->L, e:R->K if  *)
(* z * i(h) = i(g) and c * e(h) = e(g) for some g, h in R with e(h) <> 0.    *)
(* ------------------------------------------------------------------------- *)

let FRAC_VALUE_CROSS = prove
 (`!(R:A ring) (L:B ring) i z g h g' h'.
        ring_monomorphism(R,L) i /\ z IN ring_carrier L /\
        g IN ring_carrier R /\ h IN ring_carrier R /\
        g' IN ring_carrier R /\ h' IN ring_carrier R /\
        ring_mul L z (i h) = i g /\ ring_mul L z (i h') = i g'
        ==> ring_mul R g h' = ring_mul R g' h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  SUBGOAL_THEN
   `(i:A->B) g IN ring_carrier L /\ i h IN ring_carrier L /\
    i g' IN ring_carrier L /\ i h' IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; RING_TAC]);;

let FRAC_VALUE_UNIQUE = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e z c d.
        ring_monomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        integral_domain K /\
        (z IN ring_carrier L /\ c IN ring_carrier K /\
         ?g1 h1. g1 IN ring_carrier R /\ h1 IN ring_carrier R /\
                 ~(e h1 = ring_0 K) /\
                 ring_mul L z (i h1) = i g1 /\ ring_mul K c (e h1) = e g1) /\
        (z IN ring_carrier L /\ d IN ring_carrier K /\
         ?g2 h2. g2 IN ring_carrier R /\ h2 IN ring_carrier R /\
                 ~(e h2 = ring_0 K) /\
                 ring_mul L z (i h2) = i g2 /\ ring_mul K d (e h2) = e g2)
        ==> c = d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `L:B ring`; `i:A->B`; `z:B`;
                 `g1:A`; `h1:A`; `g2:A`; `h2:A`] FRAC_VALUE_CROSS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `e:A->C`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  DISCH_TAC THEN
  MP_TAC(INST [`(e:A->C) g1`,`u1:C`; `(e:A->C) h1`,`v1:C`;
               `(e:A->C) g2`,`u2:C`; `(e:A->C) h2`,`v2:C`]
   (INTEGRAL_DOMAIN_RULE
     `integral_domain (K:C ring) /\ ring_mul K c v1 = u1 /\
      ring_mul K d v2 = u2 /\ ring_mul K u1 v2 = ring_mul K u2 v1 /\
      ~(v1 = ring_0 K) /\ ~(v2 = ring_0 K)
      ==> c = d`)) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let FRAC_VALUE_EMBED = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e g.
        ring_homomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        ~(ring_1 K = ring_0 K) /\ g IN ring_carrier R
        ==> i g IN ring_carrier L /\ e g IN ring_carrier K /\
            ?g' h. g' IN ring_carrier R /\ h IN ring_carrier R /\
                   ~(e h = ring_0 K) /\
                   ring_mul L (i g) (i h) = i g' /\
                   ring_mul K (e g) (e h) = e g'`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_1; RING_1;
    RING_MUL_RID]);;

let FRAC_VALUE_NEG = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e z c.
        ring_homomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        (z IN ring_carrier L /\ c IN ring_carrier K /\
         ?g1 h1. g1 IN ring_carrier R /\ h1 IN ring_carrier R /\
                 ~(e h1 = ring_0 K) /\
                 ring_mul L z (i h1) = i g1 /\ ring_mul K c (e h1) = e g1)
        ==> ring_neg L z IN ring_carrier L /\
            ring_neg K c IN ring_carrier K /\
            ?g h. g IN ring_carrier R /\ h IN ring_carrier R /\
                  ~(e h = ring_0 K) /\
                  ring_mul L (ring_neg L z) (i h) = i g /\
                  ring_mul K (ring_neg K c) (e h) = e g`,
  ASM_SMT_TAC[RING_NEG; RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_NEG;
    RING_MUL_LNEG]);;

let FRAC_VALUE_ADD = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e z w c d.
        ring_homomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        integral_domain K /\
        (z IN ring_carrier L /\ c IN ring_carrier K /\
         ?g1 h1. g1 IN ring_carrier R /\ h1 IN ring_carrier R /\
                 ~(e h1 = ring_0 K) /\
                 ring_mul L z (i h1) = i g1 /\ ring_mul K c (e h1) = e g1) /\
        (w IN ring_carrier L /\ d IN ring_carrier K /\
         ?g2 h2. g2 IN ring_carrier R /\ h2 IN ring_carrier R /\
                 ~(e h2 = ring_0 K) /\
                 ring_mul L w (i h2) = i g2 /\ ring_mul K d (e h2) = e g2)
        ==> ring_add L z w IN ring_carrier L /\
            ring_add K c d IN ring_carrier K /\
            ?g h. g IN ring_carrier R /\ h IN ring_carrier R /\
                  ~(e h = ring_0 K) /\
                  ring_mul L (ring_add L z w) (i h) = i g /\
                  ring_mul K (ring_add K c d) (e h) = e g`,
  let lemma = REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul (r:D ring) z h1 = g1 /\ ring_mul r w h2 = g2
    ==> ring_mul r (ring_add r z w) (ring_mul r h1 h2) =
        ring_add r (ring_mul r g1 h2) (ring_mul r g2 h1)`) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add R (ring_mul R g1 h2) (ring_mul R g2 h1):A`;
    `ring_mul R h1 h2:A`] THEN
  MP_TAC(ISPECL [`R:A ring`; `L:B ring`; `i:A->B`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`R:A ring`; `L:B ring`; `i:A->B`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`R:A ring`; `K:C ring`; `e:A->C`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`R:A ring`; `K:C ring`; `e:A->C`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
    RING_HOMOMORPHISM_IN_CARRIER] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC lemma THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let FRAC_VALUE_MUL = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e z w c d.
        ring_homomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        integral_domain K /\
        (z IN ring_carrier L /\ c IN ring_carrier K /\
         ?g1 h1. g1 IN ring_carrier R /\ h1 IN ring_carrier R /\
                 ~(e h1 = ring_0 K) /\
                 ring_mul L z (i h1) = i g1 /\ ring_mul K c (e h1) = e g1) /\
        (w IN ring_carrier L /\ d IN ring_carrier K /\
         ?g2 h2. g2 IN ring_carrier R /\ h2 IN ring_carrier R /\
                 ~(e h2 = ring_0 K) /\
                 ring_mul L w (i h2) = i g2 /\ ring_mul K d (e h2) = e g2)
        ==> ring_mul L z w IN ring_carrier L /\
            ring_mul K c d IN ring_carrier K /\
            ?g h. g IN ring_carrier R /\ h IN ring_carrier R /\
                  ~(e h = ring_0 K) /\
                  ring_mul L (ring_mul L z w) (i h) = i g /\
                  ring_mul K (ring_mul K c d) (e h) = e g`,
  let lemma = REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul (r:D ring) z h1 = g1 /\ ring_mul r w h2 = g2
    ==> ring_mul r (ring_mul r z w) (ring_mul r h1 h2) = ring_mul r g1 g2`) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
  MAP_EVERY EXISTS_TAC [`ring_mul R g1 g2:A`; `ring_mul R h1 h2:A`] THEN
  MP_TAC(ISPECL [`R:A ring`; `L:B ring`; `i:A->B`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`R:A ring`; `K:C ring`; `e:A->C`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
    RING_HOMOMORPHISM_IN_CARRIER] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC lemma THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let FRAC_VALUE_INV_LEMMA_1 = prove
 (`!r z h g:D.
      field r /\ z IN ring_carrier r /\ h IN ring_carrier r /\
      ~(z = ring_0 r) /\ ring_mul r z h = g
      ==> ring_mul r (ring_inv r z) g = h`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIELD_TAC);;

let FRAC_VALUE_INV = prove
 (`!(R:A ring) (L:B ring) (K:C ring) i e z c.
        ring_monomorphism(R,L) i /\ ring_homomorphism(R,K) e /\
        field L /\ field K /\
        (z IN ring_carrier L /\ c IN ring_carrier K /\
         ?g1 h1. g1 IN ring_carrier R /\ h1 IN ring_carrier R /\
                 ~(e h1 = ring_0 K) /\
                 ring_mul L z (i h1) = i g1 /\ ring_mul K c (e h1) = e g1) /\
        ~(c = ring_0 K)
        ==> ring_inv L z IN ring_carrier L /\
            ring_inv K c IN ring_carrier K /\
            ?g h. g IN ring_carrier R /\ h IN ring_carrier R /\
                  ~(e h = ring_0 K) /\
                  ring_mul L (ring_inv L z) (i h) = i g /\
                  ring_mul K (ring_inv K c) (e h) = e g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_INV] THEN
  MAP_EVERY EXISTS_TAC [`h1:A`; `g1:A`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; FIELD_MUL_EQ_0;
    RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_0; FRAC_VALUE_INV_LEMMA_1]);;

(* ------------------------------------------------------------------------- *)
(* The concrete setting: R = coordinate ring, L = function field, K = f.     *)
(* ------------------------------------------------------------------------- *)

let EC_EVAL_IN_CARRIER = prove
 (`!f x0 y0:A g.
        y0 IN ring_carrier f ==> ec_eval f (x0,y0) g IN ring_carrier f`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; ec_eval; RING_ADD; RING_MUL; POLY_EVAL]);;

let FIELD_EQ_DIV_ALT = prove
 (`!f a b c:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> (c = ring_div f a b <=>
             c IN ring_carrier f /\ ring_mul f c b = a)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_DIV; FIELD_DIV_RMUL];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    FIELD_TAC]);;

let EC_FAT_BASICS = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> field(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ring_monomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fembed(f,a1,a2,a3,a4,a6)) /\
            ring_homomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fembed(f,a1,a2,a3,a4,a6)) /\
            ring_homomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),f)
                             (ec_eval f (x0,y0)) /\
            integral_domain f`,
  SIMP_TAC[EC_FFIELD_BASICS; RING_HOMOMORPHISM_EC_EVAL;
           RING_MONOMORPHISM_IMP_HOMOMORPHISM; FIELD_IMP_INTEGRAL_DOMAIN]);;

let EC_FAT_ALT = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\ ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> (ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c <=>
             z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
             c IN ring_carrier f /\
             ?g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                   h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                   ~(ec_eval f (x0,y0) h = ring_0 f) /\
                   ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                            (ec_fembed(f,a1,a2,a3,a4,a6) h) =
                   ec_fembed(f,a1,a2,a3,a4,a6) g /\
                   ring_mul f c (ec_eval f (x0,y0) h) = ec_eval f (x0,y0) g)`,
  ASM_SMT_TAC[ec_curve; ec_fat; FIELD_EQ_DIV_ALT;
    EC_EVAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The value of a function at a point and its basic algebraic properties.   *)
(* ------------------------------------------------------------------------- *)

let EC_FAT_IN_CARRIER = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\ ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            c IN ring_carrier f`,
  ASM_SMT_TAC[EC_FAT_ALT]);;

let EC_FAT_UNIQUE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z d
        ==> c = d`,
  ASM_SMT_TAC[EC_FAT_BASICS; EC_FAT_ALT; FRAC_VALUE_UNIQUE]);;

let EC_FVAL = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) z = c`,
  ASM_SMT_TAC[ec_fval; EC_FAT_UNIQUE]);;

let EC_FREG = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> (ec_freg(f,a1,a2,a3,a4,a6) (x0,y0) z <=>
             ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z
                   (ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) z))`,
  ASM_SMT_TAC[ec_freg; ec_fval]);;

let EC_FAT_EMBED = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_fembed(f,a1,a2,a3,a4,a6) g) (ec_eval f (x0,y0) g)`,
  ASM_SMT_TAC[EC_FAT_BASICS; EC_FAT_ALT; FRAC_VALUE_EMBED; FIELD_NONTRIVIAL]);;

let EC_FAT_FPOLY = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        p IN ring_carrier(poly_ring f (:1))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_fpoly(f,a1,a2,a3,a4,a6) p) (poly_eval f p x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `(p:(1->num)->A,poly_0(f:A ring):(1->num)->A)`]
    EC_FAT_EMBED) THEN
  ASM_SMT_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; EC_LINEAR_CUBIC;
    POLY_0_1_IN_RING; ec_curve; ec_fpoly; ec_eval; POLY_EVAL_0; RING_MUL_LZERO;
    RING_ADD_RZERO; POLY_EVAL]);;

let EC_FAT_GENERIC = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) x0 /\
            ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) y0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ec_X(f:A ring)`] EC_FAT_EMBED) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ec_Y(f:A ring)`] EC_FAT_EMBED) THEN
  ASM_SMT_TAC[ec_curve; ec_X; ec_Y; ec_eval; POLY_EVAL_0; POLY_EVAL_1;
    POLY_EVAL_VAR; RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LZERO;
    RING_ADD_RZERO]);;

let EC_FAT_OF_NUM = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) n)
                  (ring_of_num f n)`,
  ASM_SMT_TAC[EC_FAT_BASICS; EC_FAT_EMBED; RING_OF_NUM;
    RING_HOMOMORPHISM_RING_OF_NUM]);;

let EC_FAT_0 = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_0 (ec_ffield(f,a1,a2,a3,a4,a6))) (ring_0 f)`,
  ASM_SMT_TAC[EC_FAT_OF_NUM; RING_OF_NUM_0]);;

let EC_FAT_1 = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_1 (ec_ffield(f,a1,a2,a3,a4,a6))) (ring_1 f)`,
  ASM_SMT_TAC[EC_FAT_OF_NUM; RING_OF_NUM_1]);;

let EC_FAT_NEG = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z) (ring_neg f c)`,
  ASM_SMT_TAC[EC_FAT_BASICS; EC_FAT_ALT; FRAC_VALUE_NEG]);;

let EC_FAT_ADD = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z w c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) w d
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
                  (ring_add f c d)`,
  ASM_SMT_TAC[EC_FAT_BASICS; EC_FAT_ALT; FRAC_VALUE_ADD]);;

let EC_FAT_SUB = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z w c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) w d
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
                  (ring_sub f c d)`,
  ASM_SMT_TAC[ring_sub; EC_FAT_ADD; EC_FAT_NEG]);;

let EC_FAT_MUL = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z w c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) w d
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
                  (ring_mul f c d)`,
  ASM_SMT_TAC[EC_FAT_BASICS; EC_FAT_ALT; FRAC_VALUE_MUL]);;

let EC_FAT_POW = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z n)
                  (ring_pow f c n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SMT_TAC[ring_pow; EC_FAT_1; EC_FAT_MUL]);;

let EC_FAT_INV = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\ ~(c = ring_0 f)
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_inv (ec_ffield(f,a1,a2,a3,a4,a6)) z)
                  (ring_inv f c)`,
  ASM_SMT_TAC[EC_FAT_BASICS; EC_FAT_ALT; FRAC_VALUE_INV]);;

let EC_FAT_DIV = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z w c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) w d /\ ~(d = ring_0 f)
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) z w)
                  (ring_div f c d)`,
  ASM_SMT_TAC[ring_div; EC_FAT_MUL; EC_FAT_INV]);;

let EC_CURVE_YS_LEMMA_1 = prove
 (`!s a b:A. s SUBSET {a,b} ==> FINITE s /\ CARD s <= 2`,
  ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES; FINITE_SUBSET;
    CARD_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness: fibres of x, zeros of nonzero elements of R, and the finitely *)
(* many points where an element of L is not regular or vanishes.             *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_YS = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> FINITE {y | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))} /\
            CARD {y | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))} <= 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?y0:A. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y0))` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `y0:A`);
    SUBGOAL_THEN `{y | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))} = {}`
    SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES; LE_0]]] THEN
  MATCH_MP_TAC EC_CURVE_YS_LEMMA_1 THEN EXISTS_TAC `y0:A` THEN
  EXISTS_TAC `ring_sub f (ring_neg f (ring_add f (ring_mul f a1 x) a3))
                         (y0:A)` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `y:A` THEN
  UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y0))` THEN
  REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
  MP_TAC(INTEGRAL_DOMAIN_RULE
   `integral_domain (f:A ring) /\
    ring_add f (ring_pow f y 2)
      (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
    ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) a6)) /\
    ring_add f (ring_pow f y0 2)
      (ring_add f (ring_mul f a1 (ring_mul f x y0)) (ring_mul f a3 y0)) =
    ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) a6))
    ==> y = y0 \/
        y = ring_sub f (ring_neg f (ring_add f (ring_mul f a1 x) a3)) y0`) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let EC_CURVE_XSET_FINITE = prove
 (`!f a1 a2 a3 a4 a6 (s:A->bool).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ FINITE s
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            x IN s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{(x,y) | x IN s /\
             y IN {y | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))}}` THEN
  ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; EC_CURVE_YS; SUBSET; FORALL_PAIR_THM;
    IN_ELIM_PAIR_THM; IN_ELIM_THM]);;

let EC_EVAL_ZERO_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ec_eval f (x,y) g = ring_0 f}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `quadratic_conj (poly_ring f (:1))
      (ec_linear(f:A ring,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g IN
    ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g IN
    ring_carrier(poly_ring f (:1)) /\
    ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) g
      (quadratic_conj (poly_ring f (:1))
        (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g) =
    (quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) g,
     ring_0(poly_ring f (:1)))`
  MP_TAC THENL
   [ASM_SMT_TAC[ec_coordinate_ring; QUADRATIC_CONJ_IN_CARRIER;
     QUADRATIC_NORM_IN_CARRIER; QUADRATIC_MUL_CONJ; EC_LINEAR_CUBIC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`]
    RING_AUTOMORPHISM_QUADRATIC_CONJ) THEN
  ASM_SIMP_TAC[ring_automorphism; GSYM ec_coordinate_ring;
    EC_LINEAR_CUBIC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  DISCH_THEN(MP_TAC o SPEC `g:((1->num)->A)#((1->num)->A)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `N = quadratic_norm (poly_ring f (:1))
                    (ec_linear(f:A ring,a1,a2,a3,a4,a6),
                     ec_cubic(f,a1,a2,a3,a4,a6)) g` THEN
  ABBREV_TAC `h = quadratic_conj (poly_ring f (:1))
                    (ec_linear(f:A ring,a1,a2,a3,a4,a6),
                     ec_cubic(f,a1,a2,a3,a4,a6)) g` THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                       x IN {x | x IN ring_carrier f /\
                                 poly_eval f N x = ring_0 f}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_XSET_FINITE THEN ASM_SMT_TAC[POLY_ROOT_BOUND;
     FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
       INTEGRAL_DOMAIN_EC_COORDINATE_RING; ec_coordinate_ring;
       QUADRATIC_RING_CLAUSES; EC_LINEAR_CUBIC];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_EC_EVAL; RING_HOMOMORPHISM_MUL; ec_curve;
    ec_eval; RING_MUL_LZERO; EC_EVAL_IN_CARRIER; POLY_RING_CLAUSES;
    POLY_EVAL_0; RING_ADD_RZERO; POLY_EVAL]);;

let EC_FFIELD_FRACTION = prove
 (`!f a1 a2 a3 a4 a6 (z:ecL).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ?g h. g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                  h IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
                  ~(h = ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
                  ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z
                           (ec_fembed(f,a1,a2,a3,a4,a6) h) =
                  ec_fembed(f,a1,a2,a3,a4,a6) g`,
  ASM_SMT_TAC[ec_fembed; ec_ffield; FRACTION_RING_FRACTION;
    INTEGRAL_DOMAIN_EC_COORDINATE_RING]);;

let EC_FREG_COFINITE = prove
 (`!f a1 a2 a3 a4 a6:A z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ~ec_freg(f,a1,a2,a3,a4,a6) (x,y) z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FFIELD_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                       ec_eval f (x,y) h = ring_0 f}` THEN
  ASM_SIMP_TAC[EC_EVAL_ZERO_FINITE] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_CASES_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> (~p ==> q)`) THEN DISCH_TAC THEN
  REWRITE_TAC[ec_freg; ec_fat] THEN
  ASM_SMT_TAC[]);;

let EC_FAT_ZERO_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ec_fat(f,a1,a2,a3,a4,a6) (x,y) z (ring_0 f)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FFIELD_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:((1->num)->A)#((1->num)->A)`;
                       `b:((1->num)->A)#((1->num)->A)`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(a = ring_0(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`;
                   `b:((1->num)->A)#((1->num)->A)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; FIELD_MUL_EQ_0;
      RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                       ec_eval f (x,y) a = ring_0 f}` THEN
  ASM_SIMP_TAC[EC_EVAL_ZERO_FINITE] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ec_fat(f,a1,a2,a3,a4,a6) (x,y) z (ring_0 f:A)` THEN
  ASM_SIMP_TAC[EC_FAT_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((1->num)->A)#((1->num)->A)`
   (X_CHOOSE_THEN `h:((1->num)->A)#((1->num)->A)` STRIP_ASSUME_TAC) o
   last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`;
                 `a:((1->num)->A)#((1->num)->A)`;
                 `b:((1->num)->A)#((1->num)->A)`;
                 `g:((1->num)->A)#((1->num)->A)`;
                 `h:((1->num)->A)#((1->num)->A)`] FRAC_VALUE_CROSS) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_EC_EVAL; RING_HOMOMORPHISM_MUL; ec_curve;
    RING_MUL_LZERO; EC_EVAL_IN_CARRIER; FIELD_MUL_EQ_0]);;

let EC_TWO_TORSION_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ring_add f (ring_mul f (ring_of_num f 2) y)
                                       (ring_add f (ring_mul f a1 x) a3) =
                            ring_0 f}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `(ec_linear(f:A ring,a1,a2,a3,a4,a6),
                   poly_const f (ring_of_num f 2):(1->num)->A)`]
    EC_EVAL_ZERO_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; POLY_CONST;
     RING_OF_NUM; POLY_RING_CLAUSES; POLY_CONST_EQ_0; EC_LINEAR_EQ_0;
     EC_DISC_CHAR2_DEGENERATE; EC_LINEAR_CUBIC];
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET)] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
  ASM_SIMP_TAC[ec_eval; POLY_EVAL_EC_LINEAR_CUBIC; POLY_EVAL_CONST;
               RING_OF_NUM] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Specialization of points of E(L) at affine points: ec_fdef says the       *)
(* coordinates are regular there, and ec_fspec takes their values.           *)
(* ------------------------------------------------------------------------- *)

let ec_fdef = define
 `(ec_fdef(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x0:A,y0:A)
          (NONE:(ecL#ecL)option) <=> T) /\
  (ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x,y)) <=>
        ec_freg(f,a1,a2,a3,a4,a6) (x0,y0) x /\
        ec_freg(f,a1,a2,a3,a4,a6) (x0,y0) y)`;;

let ec_fspec = define
 `(ec_fspec(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x0:A,y0:A)
           (NONE:(ecL#ecL)option) = NONE) /\
  (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x,y)) =
        SOME(ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) x,
             ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) y))`;;

(* ------------------------------------------------------------------------- *)
(* Coefficients of E over L and their values; trivial facts about values.   *)
(* ------------------------------------------------------------------------- *)

let EC_FCOEFF_IN = prove
 (`!f a1 a2 a3 a4 a6 c:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ c IN ring_carrier f
        ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`,
  ASM_SMT_TAC[EC_FFIELD_BASICS; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    RING_HOMOMORPHISM_IN_CARRIER; POLY_CONST]);;

let EC_FAT_FCOEFF = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 c:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ c IN ring_carrier f
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `poly_const f (c:A):(1->num)->A`]
    EC_FAT_FPOLY) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_EVAL_CONST]);;

let EC_FAT_FREG = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c
        ==> ec_freg(f,a1,a2,a3,a4,a6) (x0,y0) z`,
  REWRITE_TAC[ec_freg] THEN MESON_TAC[]);;

let EC_FAT_NZ = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        ~ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z (ring_0 f)
        ==> ~(c = ring_0 f)`,
  MESON_TAC[]);;

let EC_FAT_NONZERO = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\ ~(c = ring_0 f)
        ==> ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`,
  ASM_SMT_TAC[EC_FAT_0; EC_FAT_UNIQUE]);;

let EC_DOUBLE_DENOM = prove
 (`!r y z:A.
        y IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_add r (ring_mul r (ring_of_num r 2) y) z =
            ring_add r y (ring_add r y z)`,
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Pushing ec_fat through ring expressions of L. EC_FAT_RULE ths z proves   *)
(* |- ec_fat E P z c for a ring expression z of L (built from atoms with   *)
(* ec_fat facts in ths, the coefficients ec_fpoly E (poly_const f c), the  *)
(* generic coordinates and numerals), using ~(d = ring_0 f) from ths for   *)
(* the value d of each divisor. The context E, P is that of the first      *)
(* ec_fat fact in ths (EC_FAT_RULE_AT gives it explicitly). Built on it:   *)
(*   EC_FAT_EQ_RULE ths th: from th: |- z = w in L, |- c = d for values;   *)
(*   EC_FVAL_TAC: rewrites ec_freg and ec_fval of expressions in the goal; *)
(*   EC_FREG_TAC: turns assumptions ec_freg E P z into ec_fat facts;       *)
(*   EC_FAT_NZ_TAC z: from ~ec_fat E P z (ring_0 f), adds ec_fat E P z c,  *)
(*   ~(c = ring_0 f) and ~(z = ring_0 L).                                   *)
(* ------------------------------------------------------------------------- *)

let is_ec_fat tm =
  match strip_comb tm with
    Const("ec_fat",_),[_;_;_;_] -> true
  | _ -> false;;

let ec_fat_context ths =
  let fth = try find (is_ec_fat o concl) ths
            with Failure _ -> failwith "ec_fat_context: no ec_fat fact" in
  match snd(strip_comb(concl fth)) with
    [e;p;_;_] -> e,p
  | _ -> failwith "ec_fat_context";;

let ec_fat_hyps =
  let bpat = `field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x0:A,y0))`
  and epat = `(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A),(x0:A,y0:A)` in
  fun (e,ptm) ths ->
    let i = term_match [] epat (mk_pair(e,ptm)) in
    let find_th t = find (fun th -> aconv (concl th) t) ths in
    try map find_th (conjuncts(instantiate i bpat))
    with Failure _ -> failwith "ec_fat_hyps: basic hypotheses missing";;

let EC_FAT_RULE_AT =
  let epat = `(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A),(x0:A,y0:A)`
  and zpat = `ring_0(f:A ring)`
  and ipat = `(c:A) IN ring_carrier f`
  and xpat = `ec_X(f:A ring)` and ypat = `ec_Y(f:A ring)` in
  fun (e,ptm) ths ->
    let i = term_match [] epat (mk_pair(e,ptm)) in
    let find_th t = find (fun th -> aconv (concl th) t) ths in
    let bths = ec_fat_hyps (e,ptm) ths in
    let ante l = end_itlist CONJ (bths @ l) in
    let bth = ante [] in
    let zero = instantiate i zpat in
    let nz th =
      let c = rand(concl th) in
      try find_th (mk_neg(mk_eq(c,zero)))
      with Failure _ ->
        failwith ("EC_FAT_RULE: no fact ~(c = 0) for "^string_of_term c) in
    let inth c =
      let t = instantiate i ipat in
      find_th (vsubst [c,rand(rator t)] t) in
    let atoms =
      filter (fun th -> let c = concl th in
                        is_ec_fat c &&
                        (match snd(strip_comb c) with
                           [e';p';_;_] -> e' = e && p' = ptm
                         | _ -> false)) ths in
    let fail_on tm =
      failwith ("EC_FAT_RULE: no value for "^string_of_term tm) in
    let rec rule tm =
      try find (fun th -> rand(rator(concl th)) = tm) atoms
      with Failure _ ->
      let op,args = strip_comb tm in
      let nm = try fst(dest_const op) with Failure _ -> fail_on tm in
      match nm,args with
        "ring_add",[_;z;w] -> MATCH_MP EC_FAT_ADD (ante [rule z; rule w])
      | "ring_sub",[_;z;w] -> MATCH_MP EC_FAT_SUB (ante [rule z; rule w])
      | "ring_mul",[_;z;w] -> MATCH_MP EC_FAT_MUL (ante [rule z; rule w])
      | "ring_neg",[_;z] -> MATCH_MP EC_FAT_NEG (ante [rule z])
      | "ring_pow",[_;z;n] -> SPEC n (MATCH_MP EC_FAT_POW (ante [rule z]))
      | "ring_inv",[_;z] ->
          let th = rule z in MATCH_MP EC_FAT_INV (ante [th; nz th])
      | "ring_div",[_;z;w] ->
          let thz = rule z and thw = rule w in
          MATCH_MP EC_FAT_DIV (ante [thz; thw; nz thw])
      | "ring_of_num",[_;n] -> SPEC n (MATCH_MP EC_FAT_OF_NUM bth)
      | "ring_0",[_] -> MATCH_MP EC_FAT_0 bth
      | "ring_1",[_] -> MATCH_MP EC_FAT_1 bth
      | "ec_fpoly",[_;p] ->
          (match strip_comb p with
             Const("poly_const",_),[_;c] ->
                MATCH_MP EC_FAT_FCOEFF (ante [inth c])
           | _ -> fail_on tm)
      | "ec_fembed",[_;g] ->
          let gth = MATCH_MP EC_FAT_GENERIC bth in
          if g = instantiate i xpat then CONJUNCT1 gth
          else if g = instantiate i ypat then CONJUNCT2 gth
          else fail_on tm
      | _ -> fail_on tm in
    rule;;

let EC_FAT_RULE ths = EC_FAT_RULE_AT (ec_fat_context ths) ths;;

let EC_FAT_EQ_RULE ths eth =
  let ctx = ec_fat_context ths in
  let l,r = dest_eq(concl eth) in
  let th1 = EC_FAT_RULE_AT ctx ths l and th2 = EC_FAT_RULE_AT ctx ths r in
  let th1' = EQ_MP (AP_THM (AP_TERM (rator(rator(concl th1))) eth)
                           (rand(concl th1))) th1 in
  MATCH_MP EC_FAT_UNIQUE
   (end_itlist CONJ (ec_fat_hyps ctx ths @ [th1'; th2]));;

let EC_FVAL_TAC : tactic = fun (asl,w as gl) ->
  let ths = map snd asl in
  let is_fv tm =
    match strip_comb tm with
      Const(("ec_fval"|"ec_freg"),_),[_;_;_] -> true
    | _ -> false in
  let tms = setify(find_terms is_fv w) in
  let doit tm =
    match strip_comb tm with
      Const(nm,_),[e;p;z] ->
        let th = EC_FAT_RULE_AT (e,p) ths z in
        if nm = "ec_freg" then [MATCH_MP EC_FAT_FREG th]
        else if rand(concl th) = tm then []
        else let bths = ec_fat_hyps (e,p) ths in
             [MATCH_MP EC_FVAL (end_itlist CONJ (bths @ [th]))]
    | _ -> failwith "EC_FVAL_TAC" in
  REWRITE_TAC(flat(map doit tms)) gl;;

let EC_FREG_TAC : tactic = fun (asl,w as gl) ->
  let ths = map snd asl in
  let is_freg tm =
    match strip_comb tm with
      Const("ec_freg",_),[_;_;_] -> true
    | _ -> false in
  let conv th =
    match snd(strip_comb(concl th)) with
      [e;p;z] ->
        let bths = ec_fat_hyps (e,p) ths in
        let fth = EQ_MP (SPEC z (MATCH_MP EC_FREG (end_itlist CONJ bths)))
                        th in
        let cth = MATCH_MP EC_FAT_IN_CARRIER
                   (end_itlist CONJ [hd bths; last bths; fth]) in
        CONJ fth (CONJUNCT2 cth)
    | _ -> failwith "EC_FREG_TAC" in
  MAP_EVERY (STRIP_ASSUME_TAC o conv) (filter (is_freg o concl) ths) gl;;

let EC_FAT_NZ_TAC tm : tactic = fun (asl,w as gl) ->
  let ths = map snd asl in
  let th = EC_FAT_RULE ths tm in
  let nth = find (fun th' -> let c = concl th' in
                             is_neg c && is_ec_fat (rand c) &&
                             rand(rator(rand c)) = tm) ths in
  let cth = MATCH_MP EC_FAT_NZ (CONJ th nth) in
  let bths = ec_fat_hyps (ec_fat_context [th]) ths in
  let zth = MATCH_MP EC_FAT_NONZERO (end_itlist CONJ (bths @ [th; cth])) in
  (ASSUME_TAC th THEN ASSUME_TAC cth THEN ASSUME_TAC zth) gl;;

(* ------------------------------------------------------------------------- *)
(* Specialization of the generic point and of negatives.                     *)
(* ------------------------------------------------------------------------- *)

let EC_FSPEC_GENERIC = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
                   (ec_generic(f,a1,a2,a3,a4,a6)) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
                    (ec_generic(f,a1,a2,a3,a4,a6)) = SOME(x0,y0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FAT_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_generic; ec_fdef; ec_fspec] THEN EC_FVAL_TAC);;

let EC_FSPEC_NEG = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) p
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
                   (ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6)) p) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
                    (ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6)) p) =
            ec_neg(f,a1,a2,a3,a4,a6) (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) p)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_fcurve; ec_neg; ec_fdef;
    ec_fspec] THEN
  MAP_EVERY X_GEN_TAC [`u:ecL`; `v:ecL`] THEN STRIP_TAC THEN
  EC_FREG_TAC THEN EC_FVAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Addition at a single point: the three branches of ec_add.                 *)
(* ------------------------------------------------------------------------- *)

let EC_FSPEC_ADD_ZERO = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A x1 y1 x2 y2.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x2,y2)) /\
        x1 = x2 /\
        ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
          (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y2
            (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) x2)
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))) =
        ring_0(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x2,y2))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x2,y2))) =
            ec_add(f,a1,a2,a3,a4,a6)
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)))
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x2,y2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2 ec_fdef] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  EC_FREG_TAC THEN
  FIRST_ASSUM((fun th -> W(fun (asl,w) ->
    ASSUME_TAC(EC_FAT_EQ_RULE (map snd asl) th))) o check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[ec_fcurve; ec_add; ec_fspec; ec_fdef]);;

let EC_FSPEC_DOUBLE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A x1 y1.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)) /\
        ~ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
           (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) x1)
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))))
           (ring_0 f)
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x1,y1))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x1,y1))) =
            ec_add(f,a1,a2,a3,a4,a6)
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)))
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2 ec_fdef] THEN STRIP_TAC THEN
  EC_FREG_TAC THEN
  EC_FAT_NZ_TAC
   `ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) y1
     (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
       (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) x1)
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))))` THEN
  SUBGOAL_THEN
   `~(ring_add f
       (ring_mul f (ring_of_num f 2)
                   (ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) y1))
       (ring_add f (ring_mul f a1 (ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) x1))
                   a3) =
      ring_0 f)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_DOUBLE_DENOM; RING_ADD; RING_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_fcurve; ec_add; ec_fspec] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ec_fdef; ec_fspec] THEN EC_FVAL_TAC);;

let EC_FSPEC_ADD_CHORD = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A x1 y1 x2 y2.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)) /\
        ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x2,y2)) /\
        ~(x1 = x2) /\
        ~ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
             (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) x2 x1) (ring_0 f)
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x2,y2))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
                     (SOME(x1,y1)) (SOME(x2,y2))) =
            ec_add(f,a1,a2,a3,a4,a6)
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x1,y1)))
              (ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0) (SOME(x2,y2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2 ec_fdef] THEN STRIP_TAC THEN
  EC_FREG_TAC THEN
  EC_FAT_NZ_TAC `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x2 x1` THEN
  SUBGOAL_THEN
   `~(ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) x1 =
      ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) x2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_SUB_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_fcurve; ec_add; ec_fspec] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ec_fdef; ec_fspec] THEN EC_FVAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cofinite sets of affine points.                                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_PAIR_MONO = prove
 (`!P Q R:A->B->bool.
        FINITE {(x,y) | P x y /\ ~Q x y} /\
        (!x y. P x y /\ Q x y ==> R x y)
        ==> FINITE {(x,y) | P x y /\ ~R x y}`,
  ASM_SMT_TAC[FINITE_SUBSET]);;

let FINITE_PAIR_AND = prove
 (`!P Q R:A->B->bool.
        FINITE {(x,y) | P x y /\ ~Q x y} /\
        FINITE {(x,y) | P x y /\ ~R x y}
        ==> FINITE {(x,y) | P x y /\ ~(Q x y /\ R x y)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[FINITE_UNION]);;

let FINITE_PAIR_MONO2 = prove
 (`!P Q R S:A->B->bool.
        (!x y. P x y /\ Q x y /\ R x y ==> S x y)
        ==> FINITE {(x,y) | P x y /\ ~Q x y}
            ==> FINITE {(x,y) | P x y /\ ~R x y}
            ==> FINITE {(x,y) | P x y /\ ~S x y}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_PAIR_MONO THEN
  EXISTS_TAC `\x y. (Q:A->B->bool) x y /\ R x y` THEN
  ASM_SIMP_TAC[FINITE_PAIR_AND]);;

let EC_FDEF_COFINITE = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) p
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ~ec_fdef(f,a1,a2,a3,a4,a6) (x,y) p}`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_fdef] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE `{(x:A,y:A) | F} = {}`; FINITE_EMPTY];
    ASM_SIMP_TAC[ec_fcurve; ec_curve; FINITE_PAIR_AND; EC_FREG_COFINITE]]);;

(* ------------------------------------------------------------------------- *)
(* Specialization of sums.                                                   *)
(* ------------------------------------------------------------------------- *)

let EC_FSPEC_ADD = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) p /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) q
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                            ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y) p /\
                              ec_fdef(f,a1,a2,a3,a4,a6) (x,y) q /\
                              ec_fdef(f,a1,a2,a3,a4,a6) (x,y)
                                (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6)) p q) /\
                              ec_fspec(f,a1,a2,a3,a4,a6) (x,y)
                                (ec_add(ec_fcurve(f,a1,a2,a3,a4,a6)) p q) =
                              ec_add(f,a1,a2,a3,a4,a6)
                                (ec_fspec(f,a1,a2,a3,a4,a6) (x,y) p)
                                (ec_fspec(f,a1,a2,a3,a4,a6) (x,y) q))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `p:(ecL#ecL)option = NONE` THENL
   [ASM_SIMP_TAC[ec_fcurve; ec_add; ec_fdef; ec_fspec; EC_FDEF_COFINITE];
    ALL_TAC] THEN
  ASM_CASES_TAC `q:(ecL#ecL)option = NONE` THENL
   [ASM_SIMP_TAC[ec_fcurve; ec_add; ec_fdef; ec_fspec; EC_FDEF_COFINITE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `p:(ecL#ecL)option` (cases "option")) THEN
  MP_TAC(ISPEC `q:(ecL#ecL)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x2:ecL`; `y2:ecL`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY X_GEN_TAC [`x1:ecL`; `y1:ecL`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `field(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_FFIELD_BASICS]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_fcurve; ec_curve] o
    check ((=) `SOME(x1:ecL,y1:ecL)` o rand o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_fcurve; ec_curve] o
    check ((=) `SOME(x2:ecL,y2:ecL)` o rand o concl)) THEN
  ASM_CASES_TAC
   `x1:ecL = x2 /\
    ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) y1
      (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y2
        (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
          (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) x2)
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))) =
    ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_PAIR_MONO THEN
    EXISTS_TAC
     `\x y. ec_fdef(f:A ring,a1,a2,a3,a4,a6) (x,y) (SOME(x2,y1)) /\
            ec_fdef(f,a1,a2,a3,a4,a6) (x,y) (SOME(x2,y2))` THEN
    ASM_SIMP_TAC[FINITE_PAIR_AND; EC_FDEF_COFINITE; EC_FSPEC_ADD_ZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `x1:ecL = x2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
                   `x2:ecL`; `y1:ecL`; `y2:ecL`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; EC_FCOEFF_IN; GSYM ec_fcurve] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC FINITE_PAIR_MONO THEN
    EXISTS_TAC
     `\x y. ec_fdef(f:A ring,a1,a2,a3,a4,a6) (x,y) (SOME(x2,y1)) /\
            ~ec_fat(f,a1,a2,a3,a4,a6) (x,y)
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
                (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) y1
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1)) x2)
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))))
              (ring_0 f)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PAIR_AND THEN CONJ_TAC THENL
       [MATCH_MP_TAC EC_FDEF_COFINITE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[] THEN MATCH_MP_TAC EC_FAT_ZERO_FINITE THEN
        ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
         `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1) IN
          ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
          ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3) IN
          ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[EC_FCOEFF_IN]; RING_CARRIER_TAC]];
      ASM_SMT_TAC[EC_FSPEC_DOUBLE]];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_PAIR_MONO THEN
  EXISTS_TAC
   `\x y. ec_fdef(f:A ring,a1,a2,a3,a4,a6) (x,y) (SOME(x1,y1)) /\
          ec_fdef(f,a1,a2,a3,a4,a6) (x,y) (SOME(x2,y2)) /\
          ~ec_fat(f,a1,a2,a3,a4,a6) (x,y)
             (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) x2 x1) (ring_0 f)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC FINITE_PAIR_AND THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[EC_FDEF_COFINITE; EC_FAT_ZERO_FINITE; RING_SUB;
      RING_SUB_EQ_0];
    ASM_SMT_TAC[EC_FSPEC_ADD_CHORD]]);;

(* ------------------------------------------------------------------------- *)
(* Over an algebraically closed field y^2 + c y = d has a root.              *)
(* ------------------------------------------------------------------------- *)

let ALGCLOSED_QUADRATIC_ROOT = prove
 (`!f:A ring c d.
        algebraically_closed_field f /\
        c IN ring_carrier f /\ d IN ring_carrier f
        ==> ?y. y IN ring_carrier f /\
                ring_add f (ring_pow f y 2) (ring_mul f c y) = d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `poly_sub f (poly_add f (poly_pow f (poly_var f one) 2)
                           (poly_mul f (poly_const f c) (poly_var f one)))
               (poly_const f d):(1->num)->A` o
   CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  ASM_SIMP_TAC[IN_POLY_RING_UNIV; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_ADD;
    RING_POLYNOMIAL_POW; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
    RING_POLYNOMIAL_VAR] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `2 <= n ==> ~(n:num = 0)`) THEN
    MATCH_MP_TAC POLY_DEG_GE_COEFF THEN EXISTS_TAC `2:num` THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_POW;
      RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR; LE_REFL;
      COEFF_POLY_SUB; COEFF_POLY_ADD; COEFF_POLY_VARPOW; COEFF_POLY_LMUL;
      COEFF_POLY_VAR; COEFF_POLY_CONST; RING_POWERSERIES_VAR; ARITH_EQ;
      RING_MUL_RZERO; RING_ADD_RZERO; RING_SUB_RZERO; RING_1;
      FIELD_NONTRIVIAL];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_ADD; POLY_EVAL_POW; POLY_EVAL_MUL;
      POLY_EVAL_VAR; POLY_EVAL_CONST; RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_POW;
      RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR;
      RING_SUB_EQ_0; RING_ADD; RING_POW; RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Cancellation in a field: (x w) / w = x.                                   *)
(* ------------------------------------------------------------------------- *)

let FIELD_DIV_MUL_CANCEL = prove
 (`!r x w:A. field r /\ x IN ring_carrier r /\ w IN ring_carrier r /\
             ~(w = ring_0 r)
             ==> ring_div r (ring_mul r x w) w = x`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* An infinite set has an element outside any finite set.                    *)
(* ------------------------------------------------------------------------- *)

let INFINITE_AVOID_FINITE = prove
 (`!s t:A->bool. INFINITE s /\ FINITE t ==> ?x. x IN s /\ ~(x IN t)`,
  REWRITE_TAC[INFINITE] THEN MESON_TAC[FINITE_SUBSET; SUBSET]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectors_iface;;
type_invention_error := ellport_ectors_tie;;
