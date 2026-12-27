(* ========================================================================= *)
(* The ring of germs of a family of rings along a net (the product modulo    *)
(* the families that vanish eventually), the map of germs induced by a       *)
(* family of ring homomorphisms, and the homomorphism from Witt vectors of   *)
(* germs to germs of truncated Witt vectors.                                 *)
(*                                                                           *)
(*   beal_jets_germ_ideal u X            the families that vanish eventually *)
(*   beal_jets_germ_ring u X             the ring of germs                   *)
(*   beal_jets_germ_ring_mk u X          the germ of a family                *)
(*   beal_jets_germ_ring_map u X Y f     the map of germs induced by f       *)
(*   beal_jets_germ_ring_raw_w p n u X   from Witt vectors of families       *)
(*   beal_jets_germ_ring_desc_w p n u X  from Witt vectors of germs          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - u:I net is a net on the index type; that p holds eventually along u is  *)
(*   eventually p u. No hypothesis on u is needed.                           *)
(* - A family of rings is X:I->A ring, a family of rings on ONE type A; its  *)
(*   product is product_ring (:I) X, whose elements are the x:I->A with      *)
(*   x i IN ring_carrier (X i) for all i                                     *)
(*   (BEAL_JETS_GERM_RING_PRODUCT_CARRIER); the statements write this        *)
(*   condition out.                                                          *)
(* - beal_jets_germ_ring u X is quotient_ring (product_ring (:I) X) of the   *)
(*   germ ideal: a ring on cosets, type ((I->A)->bool)ring;                  *)
(*   beal_jets_germ_ring_mk u X is ring_coset.                               *)
(* - beal_jets_germ_ring_map u X Y f applies f:I->A->B to a representative   *)
(*   chosen by @ (BEAL_JETS_GERM_RING_SURJ is the existence theorem), and    *)
(*   the hypothesis !i. ring_homomorphism (X i,Y i) (f i) is in the          *)
(*   statements.                                                             *)
(* - Witt vectors: Beal/beal_lib_witt.ml. The truncated Witt vectors over r  *)
(*   are beal_witt p n r; the ring of all Witt vectors is                    *)
(*   rh_marginal_witt_packing_full p r (carrier: all sequences in r), the    *)
(*   truncation from it is beal_witt_trunc r n (BEAL_WITT_OF_FULL), the      *)
(*   Teichmuller element of a in it is the sequence                          *)
(*   \j. if j = 0 then a else ring_0 r, and in the truncated ring            *)
(*   beal_witt_teich r n a (BEAL_WITT_TEICH_FULL). A Witt vector over the    *)
(*   product ring is x:num->I->A (slot j, index i);                          *)
(*   beal_jets_germ_ring_raw_w sends it to the germ of the family            *)
(*   i |-> (j |-> x j i). beal_jets_germ_ring_desc_w is                      *)
(*   beal_jets_germ_ring_raw_w at a preimage chosen by @ under               *)
(*   beal_witt_map (beal_jets_germ_ring_mk u X) (BEAL_WITT_MAP_SURJECTIVE    *)
(*   gives the preimage).                                                    *)
(* - BEAL_JETS_GERM_RING_DESC_W_TEICH is the law of Teichmuller elements for *)
(*   beal_jets_germ_ring_desc_w, on the truncated ring;                      *)
(*   Beal/beal_jets_place.ml uses beal_jets_germ_ring_desc_w and this law,   *)
(*   without the full ring.                                                  *)
(* Theorems.                                                                 *)
(* - BEAL_JETS_GERM_RING_PRODUCT_CARRIER, _PRODUCT_OPS: the product of the   *)
(*   family (elements, pointwise operations). BEAL_JETS_GERM_IDEAL: the germ *)
(*   ideal is an ideal.                                                      *)
(* - BEAL_JETS_GERM_RING_SURJ, _EQ_ZERO, _EQ, _CAST_ZERO: every germ is the  *)
(*   germ of a family; the germ of x is zero iff x vanishes eventually; two  *)
(*   families have the same germ iff they agree eventually; a natural number *)
(*   that is zero in every X i is zero in the ring of germs.                 *)
(* - BEAL_JETS_GERM_RING_MK, _MK_EPI, _MAP, _RAW_W, _DESC_W: the maps are    *)
(*   ring homomorphisms. _MAP_MK, _DESC_W_MAP: the values of                 *)
(*   beal_jets_germ_ring_map and beal_jets_germ_ring_desc_w on               *)
(*   representatives.                                                        *)
(* - BEAL_JETS_GERM_RING_DESCEND: a map g with g (e x) = h x on the carrier, *)
(*   e an epimorphism and h a homomorphism, is a homomorphism (apply it with *)
(*   ISPECL: its three ring types are type variables).                       *)
(* - BEAL_JETS_GERM_RING_HOM_COMPOSE: RING_HOMOMORPHISM_COMPOSE with the     *)
(*   composite written as the abstraction \x. g (f x).                       *)
(* Order: BEAL_JETS_GERM_RING_MAP_MK stands before _MAP and _DESC_W_MAP      *)
(* before _DESC_W (the proofs of the homomorphism statements use them).      *)
(* Inputs: Beal/beal_jets_late_ghost.ml (it loads the Witt library           *)
(* Beal/beal_lib_witt.ml and Tensor/rh_marginal_witt_packing.ml);            *)
(* Multivariate/metric.ml (nets, eventually) and Library/ringtheory.ml       *)
(* (product_ring, quotient_ring).                                            *)
(* Arithmetic priority: num (the file has no real number; every natural      *)
(* number binder is annotated all the same).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_late_ghost.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring of germs.                                                        *)
(* ------------------------------------------------------------------------- *)

(* The elements of the product of the family *)
let BEAL_JETS_GERM_RING_PRODUCT_CARRIER = prove
 (`!(X:I->A ring) x.
        x IN ring_carrier (product_ring (:I) X) <=>
        !i. x i IN ring_carrier (X i)`,
  REWRITE_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM; IN_UNIV;
              EXTENSIONAL_UNIV]);;

(* The operations of the product of the family are pointwise *)
let BEAL_JETS_GERM_RING_PRODUCT_OPS = prove
 (`!(X:I->A ring).
        ring_0 (product_ring (:I) X) = (\i. ring_0 (X i)) /\
        ring_1 (product_ring (:I) X) = (\i. ring_1 (X i)) /\
        (!x. ring_neg (product_ring (:I) X) x = (\i. ring_neg (X i) (x i))) /\
        (!x y. ring_add (product_ring (:I) X) x y =
               (\i. ring_add (X i) (x i) (y i))) /\
        (!x y. ring_sub (product_ring (:I) X) x y =
               (\i. ring_sub (X i) (x i) (y i))) /\
        (!x y. ring_mul (product_ring (:I) X) x y =
               (\i. ring_mul (X i) (x i) (y i)))`,
  REWRITE_TAC[ring_sub; PRODUCT_RING; RESTRICTION_UNIV]);;

(* A map that agrees through an epimorphism with a ring homomorphism is a    *)
(* ring homomorphism.                                                        *)
let BEAL_JETS_GERM_RING_DESCEND = prove
 (`!(r:A ring) (s:B ring) (t:C ring) e h g.
        ring_epimorphism (r,s) e /\ ring_homomorphism (r,t) h /\
        (!x. x IN ring_carrier r ==> g (e x) = h x)
        ==> ring_homomorphism (s,t) g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier s ==> ?x:A. x IN ring_carrier r /\ e x = y`
  (LABEL_TAC "surj") THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ASSUME `ring_homomorphism (r:A ring,t:C ring) h`) THEN
  MP_TAC(ASSUME `ring_homomorphism (r:A ring,s:B ring) e`) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ring_homomorphism] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [ring_homomorphism] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ec") (CONJUNCTS_THEN2
   (LABEL_TAC "e0") (CONJUNCTS_THEN2 (LABEL_TAC "e1") (CONJUNCTS_THEN2
   (LABEL_TAC "en") (CONJUNCTS_THEN2 (LABEL_TAC "ea")
   (LABEL_TAC "em")))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hc") (CONJUNCTS_THEN2
   (LABEL_TAC "h0") (CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2
   (LABEL_TAC "hn") (CONJUNCTS_THEN2 (LABEL_TAC "ha")
   (LABEL_TAC "hm")))))) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL]);;

(* The composite of two ring homomorphisms, written as an abstraction *)
let BEAL_JETS_GERM_RING_HOM_COMPOSE = prove
 (`!(r1:A ring) (r2:B ring) (r3:C ring) f g.
        ring_homomorphism (r1,r2) f /\ ring_homomorphism (r2,r3) g
        ==> ring_homomorphism (r1,r3) (\x. g (f x))`,
  REWRITE_TAC[REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE]);;

(* The germ ideal: the families that vanish eventually *)
let beal_jets_germ_ideal = new_definition
 `beal_jets_germ_ideal (u:I net) (X:I->A ring) =
    {x | x IN ring_carrier (product_ring (:I) X) /\
         eventually (\i. x i = ring_0 (X i)) u}`;;

(* The germ ideal is an ideal *)
let BEAL_JETS_GERM_IDEAL = prove
 (`!(u:I net) (X:I->A ring).
        ring_ideal (product_ring (:I) X) (beal_jets_germ_ideal u X)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ring_ideal; beal_jets_germ_ideal; SUBSET; IN_ELIM_THM; RING_0; RING_NEG;
    RING_ADD; RING_MUL; BEAL_JETS_GERM_RING_PRODUCT_OPS; EVENTUALLY_TRUE;
    BEAL_JETS_GERM_RING_PRODUCT_CARRIER] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; RING_NEG_0];
    ASM_SMT_TAC[EVENTUALLY_AND; EVENTUALLY_MONO; RING_ADD_LZERO];
    ASM_SMT_TAC[EVENTUALLY_MONO; RING_MUL_RZERO]]);;

(* The ring of germs *)
let beal_jets_germ_ring = new_definition
 `beal_jets_germ_ring (u:I net) (X:I->A ring) =
    quotient_ring (product_ring (:I) X) (beal_jets_germ_ideal u X)`;;

(* The germ of a family *)
let beal_jets_germ_ring_mk = new_definition
 `beal_jets_germ_ring_mk (u:I net) (X:I->A ring) =
    ring_coset (product_ring (:I) X) (beal_jets_germ_ideal u X)`;;

(* beal_jets_germ_ring_mk u X is a ring homomorphism *)
let BEAL_JETS_GERM_RING_MK = prove
 (`!(u:I net) (X:I->A ring).
        ring_homomorphism (product_ring (:I) X,beal_jets_germ_ring u X)
                          (beal_jets_germ_ring_mk u X)`,
  ASM_SMT_TAC[beal_jets_germ_ring; beal_jets_germ_ring_mk;
    RING_HOMOMORPHISM_RING_COSET; BEAL_JETS_GERM_IDEAL]);;

(* It is an epimorphism: the form that the Witt library takes *)
let BEAL_JETS_GERM_RING_MK_EPI = prove
 (`!(u:I net) (X:I->A ring).
        ring_epimorphism (product_ring (:I) X,beal_jets_germ_ring u X)
                         (beal_jets_germ_ring_mk u X)`,
  ASM_SMT_TAC[beal_jets_germ_ring; beal_jets_germ_ring_mk;
    RING_EPIMORPHISM_RING_COSET; BEAL_JETS_GERM_IDEAL]);;

let BEAL_JETS_GERM_RING_SURJ = prove
 (`!(u:I net) (X:I->A ring) g.
        g IN ring_carrier (beal_jets_germ_ring u X)
        ==> ?x. (!i. x i IN ring_carrier (X i)) /\
                beal_jets_germ_ring_mk u X x = g`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_GERM_RING_MK_EPI) THEN
  REWRITE_TAC[ring_epimorphism] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[IN_IMAGE; BEAL_JETS_GERM_RING_PRODUCT_CARRIER] THEN
  MESON_TAC[]);;

let BEAL_JETS_GERM_RING_EQ_ZERO = prove
 (`!(u:I net) (X:I->A ring) x.
        (!i. x i IN ring_carrier (X i))
        ==> (beal_jets_germ_ring_mk u X x = ring_0 (beal_jets_germ_ring u X) <=>
             eventually (\i. x i = ring_0 (X i)) u)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_jets_germ_ring; beal_jets_germ_ring_mk; QUOTIENT_RING_0;
    BEAL_JETS_GERM_IDEAL; RING_COSET_EQ_IDEAL;
    BEAL_JETS_GERM_RING_PRODUCT_CARRIER] THEN
  ASM_REWRITE_TAC[beal_jets_germ_ideal; IN_ELIM_THM;
                  BEAL_JETS_GERM_RING_PRODUCT_CARRIER]);;

let BEAL_JETS_GERM_RING_EQ = prove
 (`!(u:I net) (X:I->A ring) x y.
        (!i. x i IN ring_carrier (X i)) /\ (!i. y i IN ring_carrier (X i))
        ==> (beal_jets_germ_ring_mk u X x = beal_jets_germ_ring_mk u X y <=>
             eventually (\i. x i = y i) u)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_jets_germ_ring_mk; RING_COSET_EQ;
    BEAL_JETS_GERM_IDEAL; BEAL_JETS_GERM_RING_PRODUCT_CARRIER] THEN
  REWRITE_TAC[beal_jets_germ_ideal; IN_ELIM_THM;
              BEAL_JETS_GERM_RING_PRODUCT_OPS;
              BEAL_JETS_GERM_RING_PRODUCT_CARRIER] THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]);;

let BEAL_JETS_GERM_RING_CAST_ZERO = prove
 (`!(u:I net) (X:I->A ring) (n:num).
        (!i. ring_of_num (X i) n = ring_0 (X i))
        ==> ring_of_num (beal_jets_germ_ring u X) n =
            ring_0 (beal_jets_germ_ring u X)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_GERM_RING_MK) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!i. ring_of_num (product_ring (:I) (X:I->A ring)) n i =
        ring_of_num (X i) n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION; RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_GERM_RING_EQ_ZERO; EVENTUALLY_TRUE; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* The map of germs induced by a family of ring homomorphisms.               *)
(* ------------------------------------------------------------------------- *)

let beal_jets_germ_ring_map = new_definition
 `beal_jets_germ_ring_map (u:I net) (X:I->A ring) (Y:I->B ring)
                          (f:I->A->B) =
    \g. beal_jets_germ_ring_mk u Y
          (\i. f i ((@x. x IN ring_carrier (product_ring (:I) X) /\
                         beal_jets_germ_ring_mk u X x = g) i))`;;

let BEAL_JETS_GERM_RING_MAP_MK = prove
 (`!(u:I net) (X:I->A ring) (Y:I->B ring) f x.
        (!i. ring_homomorphism (X i,Y i) (f i)) /\
        (!i. x i IN ring_carrier (X i))
        ==> beal_jets_germ_ring_map u X Y f (beal_jets_germ_ring_mk u X x) =
            beal_jets_germ_ring_mk u Y (\i. f i (x i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_germ_ring_map] THEN
  ABBREV_TAC
   `x' = @x'. x' IN ring_carrier (product_ring (:I) (X:I->A ring)) /\
              beal_jets_germ_ring_mk (u:I net) X x' =
              beal_jets_germ_ring_mk u X x` THEN
  SUBGOAL_THEN
   `(x':I->A) IN ring_carrier (product_ring (:I) (X:I->A ring)) /\
    beal_jets_germ_ring_mk (u:I net) X x' = beal_jets_germ_ring_mk u X x`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_GERM_RING_PRODUCT_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_JETS_GERM_RING_PRODUCT_CARRIER] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i a. a IN ring_carrier ((X:I->A ring) i)
          ==> (f:I->A->B) i a IN ring_carrier ((Y:I->B ring) i)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_JETS_GERM_RING_EQ; EVENTUALLY_MONO]);;

(* beal_jets_germ_ring_map u X Y f is a ring homomorphism *)
let BEAL_JETS_GERM_RING_MAP = prove
 (`!(u:I net) (X:I->A ring) (Y:I->B ring) f.
        (!i. ring_homomorphism (X i,Y i) (f i))
        ==> ring_homomorphism
              (beal_jets_germ_ring u X,beal_jets_germ_ring u Y)
              (beal_jets_germ_ring_map u X Y f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`product_ring (:I) (X:I->A ring)`;
    `beal_jets_germ_ring (u:I net) (X:I->A ring)`;
    `beal_jets_germ_ring (u:I net) (Y:I->B ring)`;
    `beal_jets_germ_ring_mk (u:I net) (X:I->A ring)`;
    `beal_jets_germ_ring_mk (u:I net) (Y:I->B ring) o
     (\x:I->A. \i. (f:I->A->B) i (x i))`;
    `beal_jets_germ_ring_map (u:I net) (X:I->A ring) (Y:I->B ring) f`]
   BEAL_JETS_GERM_RING_DESCEND) THEN
  REWRITE_TAC[BEAL_JETS_GERM_RING_MK_EPI; o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `product_ring (:I) (Y:I->B ring)` THEN
    REWRITE_TAC[BEAL_JETS_GERM_RING_MK; RING_HOMOMORPHISM_COMPONENTWISE_UNIV] THEN
    X_GEN_TAC `i:I` THEN
    MATCH_MP_TAC BEAL_JETS_GERM_RING_HOM_COMPOSE THEN
    EXISTS_TAC `(X:I->A ring) i` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION; IN_UNIV];
    ASM_SMT_TAC[BEAL_JETS_GERM_RING_PRODUCT_CARRIER; BEAL_JETS_GERM_RING_MAP_MK]]);;

(* ------------------------------------------------------------------------- *)
(* Witt vectors of germs to germs of truncated Witt vectors.                 *)
(* ------------------------------------------------------------------------- *)

(* From Witt vectors of families *)
let beal_jets_germ_ring_raw_w = new_definition
 `beal_jets_germ_ring_raw_w (p:num) (n:num) (u:I net) (X:I->A ring) =
    \x. beal_jets_germ_ring_mk u (\i. beal_witt p n (X i))
          (\i. beal_witt_map (\y:I->A. y i) x)`;;

(* beal_jets_germ_ring_raw_w p n u X is a ring homomorphism *)
let BEAL_JETS_GERM_RING_RAW_W = prove
 (`!(p:num) (n:num) (u:I net) (X:I->A ring).
        prime p
        ==> ring_homomorphism
              (beal_witt p n (product_ring (:I) X),
               beal_jets_germ_ring u (\i. beal_witt p n (X i)))
              (beal_jets_germ_ring_raw_w p n u X)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_germ_ring_raw_w] THEN
  MATCH_MP_TAC BEAL_JETS_GERM_RING_HOM_COMPOSE THEN
  EXISTS_TAC `product_ring (:I) (\i. beal_witt p n ((X:I->A ring) i))` THEN
  ASM_SIMP_TAC[BEAL_JETS_GERM_RING_MK; RING_HOMOMORPHISM_COMPONENTWISE_UNIV; ETA_AX;
    BEAL_WITT_MAP; RING_HOMOMORPHISM_PRODUCT_PROJECTION; IN_UNIV]);;

(* From Witt vectors of germs *)
let beal_jets_germ_ring_desc_w = new_definition
 `beal_jets_germ_ring_desc_w (p:num) (n:num) (u:I net) (X:I->A ring) =
    \y. beal_jets_germ_ring_raw_w p n u X
          (@x. x IN ring_carrier (beal_witt p n (product_ring (:I) X)) /\
               beal_witt_map (beal_jets_germ_ring_mk u X) x = y)`;;

let BEAL_JETS_GERM_RING_DESC_W_MAP = prove
 (`!(p:num) (n:num) (u:I net) (X:I->A ring) x.
        prime p /\ x IN ring_carrier (beal_witt p n (product_ring (:I) X))
        ==> beal_jets_germ_ring_desc_w p n u X
              (beal_witt_map (beal_jets_germ_ring_mk u X) x) =
            beal_jets_germ_ring_raw_w p n u X x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_germ_ring_desc_w] THEN
  ABBREV_TAC
   `x' = @x'. x' IN ring_carrier
                 (beal_witt p n (product_ring (:I) (X:I->A ring))) /\
              beal_witt_map (beal_jets_germ_ring_mk (u:I net) X) x' =
              beal_witt_map (beal_jets_germ_ring_mk u X) x` THEN
  SUBGOAL_THEN
   `(x':num->I->A) IN ring_carrier
      (beal_witt p n (product_ring (:I) (X:I->A ring))) /\
    beal_witt_map (beal_jets_germ_ring_mk (u:I net) X) x' =
    beal_witt_map (beal_jets_germ_ring_mk u X) x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_jets_germ_ring_raw_w] THEN
  MP_TAC(ISPECL
   [`p:num`; `n:num`; `product_ring (:I) (X:I->A ring)`; `x':num->I->A`]
   BEAL_WITT_CARRIER) THEN
  MP_TAC(ISPECL
   [`p:num`; `n:num`; `product_ring (:I) (X:I->A ring)`; `x:num->I->A`]
   BEAL_WITT_CARRIER) THEN
  ASM_REWRITE_TAC[BEAL_JETS_GERM_RING_PRODUCT_CARRIER] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_JETS_GERM_RING_EQ o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WITT_CARRIER; BEAL_WITT_SLOT_MAP;
                 BEAL_JETS_GERM_RING_PRODUCT_OPS];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!m:num. eventually
             (\i:I. !j. j < m ==> (x':num->I->A) j i = x j i) (u:I net)`
  (MP_TAC o SPEC `n:num`) THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[LT; EVENTUALLY_TRUE;
      TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`; FORALL_AND_THM;
      FORALL_UNWIND_THM2; EVENTUALLY_AND] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `m:num`) THEN
    ASM_SIMP_TAC[BEAL_WITT_SLOT_MAP; BEAL_JETS_GERM_RING_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; FUN_EQ_THM; BEAL_WITT_SLOT_MAP]);;

(* beal_jets_germ_ring_desc_w p n u X is a ring homomorphism *)
let BEAL_JETS_GERM_RING_DESC_W = prove
 (`!(p:num) (n:num) (u:I net) (X:I->A ring).
        prime p
        ==> ring_homomorphism
              (beal_witt p n (beal_jets_germ_ring u X),
               beal_jets_germ_ring u (\i. beal_witt p n (X i)))
              (beal_jets_germ_ring_desc_w p n u X)`,
  ASM_SMT_TAC[BEAL_JETS_GERM_RING_DESCEND; BEAL_JETS_GERM_RING_RAW_W;
    BEAL_JETS_GERM_RING_DESC_W_MAP; BEAL_WITT_MAP_SURJECTIVE;
    BEAL_JETS_GERM_RING_MK_EPI]);;

(* The law of Teichmuller elements for beal_jets_germ_ring_desc_w (the form  *)
(* on the truncated ring)                                                    *)
let BEAL_JETS_GERM_RING_DESC_W_TEICH = prove
 (`!(p:num) (n:num) (u:I net) (X:I->A ring) x.
        prime p /\ (!i. x i IN ring_carrier (X i))
        ==> beal_jets_germ_ring_desc_w p n u X
              (beal_witt_teich (beal_jets_germ_ring u X) n
                               (beal_jets_germ_ring_mk u X x)) =
            beal_jets_germ_ring_mk u (\i. beal_witt p n (X i))
              (\i. beal_witt_teich (X i) n (x i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM(MATCH_MP BEAL_WITT_MAP_TEICH (SPEC_ALL BEAL_JETS_GERM_RING_MK));
    BEAL_JETS_GERM_RING_DESC_W_MAP; BEAL_WITT_TEICH;
    BEAL_JETS_GERM_RING_PRODUCT_CARRIER; beal_jets_germ_ring_raw_w] THEN
  AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_WITT_MAP_TEICH; RING_HOMOMORPHISM_PRODUCT_PROJECTION]);;

type_invention_error := false;;
