(* ========================================================================= *)
(* Finite structures CARRIED BY idx, FIRST PART. A finite ring or group that *)
(* is part of the data of a construction (the stage rings R i of a local     *)
(* model, the groups X i of a probe) is an (idx)ring or (idx)group, idx the  *)
(* universal index type of Tensor/tr_basic.ml. A finite structure that is    *)
(* built on another type (a quotient ring of a subring of the arena field,   *)
(* type (B->bool)ring) is moved to idx by the constants of this file.        *)
(*                                                                           *)
(*   beal_ix_code s                  the code of the finite set s:A->bool:   *)
(*                                   an injection of s into idx, chosen by   *)
(*                                   @, onto ixnums (CARD s)                 *)
(*   beal_ix_ring r                  the copy on idx of the finite ring      *)
(*                                   r:A ring: a ring with carrier           *)
(*                                   ixnums (CARD (ring_carrier r)) to which *)
(*                                   beal_ix_code (ring_carrier r) is a ring *)
(*                                   isomorphism (chosen by @: unspecified   *)
(*                                   outside the carrier, as every ring)     *)
(*                                                                           *)
(* For a finite quotient q = quotient_ring r j the stage ring is             *)
(* beal_ix_ring q and the projection is                                      *)
(* \x. beal_ix_code (ring_carrier q) (ring_coset r j x).                     *)
(* The second part, below the ring part, has the copy of a finite group      *)
(* (beal_ix_group, with beal_ix_code (group_carrier G)) and the groups on    *)
(* codes (among them the product group beal_ix_pi_group J G over a finite    *)
(* index set J of idx).                                                      *)
(*                                                                           *)
(* Junk: for an infinite set s the code is unspecified (every statement has  *)
(* FINITE); the code depends on the set only, not on a structure on it.      *)
(* Inputs: Tensor/tr_basic.ml (idx, ixnums), Library/ringtheory.ml           *)
(* (ISOMORPHIC_TRANSPORT_OF_RING), through Beal/beal_prelude.ml.             *)
(* Used in Beal/beal_local_model_construction.ml (the proof of               *)
(* BEAL_LM_EXISTS_OF_PRICE).                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The code of a finite set.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The existence theorem of the choice *)
let BEAL_IX_CODE_EXISTS = prove
 (`!s:A->bool.
        FINITE s
        ==> ?f:A->idx. (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
                       IMAGE f s = ixnums (CARD s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `CARD(s:A->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. i < CARD(s:A->bool)
        ==> (@m. m < CARD s /\ (g:num->A) m = g i) = i`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `\x:A. Ixn(@m. m < CARD(s:A->bool) /\ (g:num->A) m = x)` THEN
  ASM_SMT_TAC[IN_IMAGE; TR_BASIC_IN_IXNUMS]);;

let beal_ix_code = new_definition
 `beal_ix_code (s:A->bool) =
    @f:A->idx. (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
               IMAGE f s = ixnums (CARD s)`;;

let BEAL_IX_CODE = prove
 (`!s:A->bool.
        FINITE s
        ==> (!x y. x IN s /\ y IN s /\ beal_ix_code s x = beal_ix_code s y
                   ==> x = y) /\
            IMAGE (beal_ix_code s) s = ixnums (CARD s)`,
  ASM_SMT_TAC[BEAL_IX_CODE_EXISTS; beal_ix_code]);;

let BEAL_IX_CODE_INJ = prove
 (`!(s:A->bool) x y.
        FINITE s /\ x IN s /\ y IN s
        ==> (beal_ix_code s x = beal_ix_code s y <=> x = y)`,
  MESON_TAC[BEAL_IX_CODE]);;

(* ------------------------------------------------------------------------- *)
(* The copy of a finite ring on idx.                                         *)
(* ------------------------------------------------------------------------- *)

let beal_ix_ring = new_definition
 `beal_ix_ring (r:A ring) =
    @r':(idx)ring.
        ring_isomorphism (r,r') (beal_ix_code (ring_carrier r))`;;

let BEAL_IX_RING = prove
 (`!r:A ring.
        FINITE (ring_carrier r)
        ==> ring_isomorphism (r,beal_ix_ring r)
                             (beal_ix_code (ring_carrier r))`,
  ASM_SMT_TAC[beal_ix_ring; ISOMORPHIC_TRANSPORT_OF_RING; BEAL_IX_CODE]);;

let BEAL_IX_RING_CARRIER = prove
 (`!r:A ring.
        FINITE (ring_carrier r)
        ==> ring_carrier (beal_ix_ring r) = ixnums (CARD (ring_carrier r))`,
  ASM_SMT_TAC[BEAL_IX_RING; RING_ISOMORPHISM; BEAL_IX_CODE]);;

let BEAL_IX_RING_FINITE = prove
 (`!r:A ring.
        FINITE (ring_carrier r) ==> FINITE (ring_carrier (beal_ix_ring r))`,
  SIMP_TAC[BEAL_IX_RING_CARRIER; TR_BASIC_FINITE_IXNUMS]);;

(* ------------------------------------------------------------------------- *)
(* SECOND PART: what the probe calculus needs. The copy of a finite group on *)
(* idx, and the finite abelian groups ON CODES: on a product, on a product   *)
(* over a finite index set, on one point and on the functions from X to the  *)
(* integers mod 2.                                                           *)
(*                                                                           *)
(*   beal_ix_group G                 the copy on idx of the finite group     *)
(*                                   G:A group: a group to which             *)
(*                                   beal_ix_code (group_carrier G) is a     *)
(*                                   group isomorphism (chosen by @, as      *)
(*                                   beal_ix_ring)                           *)
(*   beal_ix_prod_group G H          on ixprod (carrier G) (carrier H),      *)
(*                                   componentwise                           *)
(*   beal_ix_pi_group J G            on ixpi J (\j. carrier (G j)),          *)
(*                                   J:idx->bool FINITE, G:idx->(idx)group,  *)
(*                                   componentwise                           *)
(*   beal_ix_unit_group              on {ixunit}                             *)
(*   beal_ix_bits_group X            on ixpi X (\x. {Ixn 0,Ixn 1}), the sum  *)
(*                                   mod 2 pointwise (X:idx->bool FINITE)    *)
(*                                                                           *)
(* The SUM OF A FINITE FAMILY in an abelian group carried by idx needs no    *)
(* constant of this file: it is group_sum G d f of Library/grouptheory.ml    *)
(* (ABELIAN_GROUP_SUM_CLAUSES, GROUP_SUM_EQ; in the prelude).                *)
(* Junk: the pi group and the bits group are specified for a FINITE index    *)
(* set only (ixfun codes a function through list_of_set).                    *)
(* Used in Beal/beal_probe_calculus_*.ml (the group argument X of the        *)
(* compound probes).                                                         *)
(* With each group on codes: its four components as functions                *)
(* (BEAL_IX_PROD_GROUP_COMPONENTS, BEAL_IX_PI_GROUP_COMPONENTS,              *)
(* BEAL_IX_BITS_GROUP_COMPONENTS) and the statement in components that the   *)
(* probe calculus uses (BEAL_IX_PROD_GROUP, BEAL_IX_PI_GROUP,                *)
(* BEAL_IX_UNIT_GROUP, BEAL_IX_BITS_GROUP); BEAL_IX_GROUP_TRANSPORT is the   *)
(* group version of ISOMORPHIC_TRANSPORT_OF_RING.                            *)
(* ------------------------------------------------------------------------- *)

(* The copy of a finite group on idx (the code depends on the carrier only)  *)
let beal_ix_group = new_definition
 `beal_ix_group (G:A group) =
    @G':(idx)group.
        group_isomorphism (G,G') (beal_ix_code (group_carrier G))`;;

let BEAL_IX_GROUP_TRANSPORT = prove
 (`!(f:A->B) G.
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ f x = f y
               ==> x = y)
        ==> ?G'. group_isomorphism (G,G') f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INJECTIVE_ON_LEFT_INVERSE; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `g:B->A` THEN DISCH_TAC THEN REWRITE_TAC[group_isomorphism] THEN
  EXISTS_TAC
   `group(IMAGE (f:A->B) (group_carrier G),f (group_id G),
          (\x. f(group_inv G ((g:B->A) x))),
          (\x y. f(group_mul G ((g:B->A) x) (g y))))` THEN
  EXISTS_TAC `g:B->A` THEN
  ASM_SIMP_TAC[CREATE_ISOMORPHIC_COPY_OF_GROUP; FUN_IN_IMAGE; GROUP_ID;
    FORALL_IN_IMAGE]);;

let BEAL_IX_GROUP = prove
 (`!G:A group.
        FINITE (group_carrier G)
        ==> group_isomorphism (G,beal_ix_group G)
                              (beal_ix_code (group_carrier G))`,
  ASM_SMT_TAC[beal_ix_group; BEAL_IX_GROUP_TRANSPORT; BEAL_IX_CODE]);;

(* The product of two groups on codes, componentwise *)
let beal_ix_prod_group = new_definition
 `beal_ix_prod_group (G:(idx)group) (H:(idx)group) =
    group(ixprod (group_carrier G) (group_carrier H),
          ixpair (group_id G) (group_id H),
          (\p. ixpair (group_inv G (ixfst p)) (group_inv H (ixsnd p))),
          (\p q. ixpair (group_mul G (ixfst p) (ixfst q))
                        (group_mul H (ixsnd p) (ixsnd q))))`;;

(* The product of a family of groups on codes, J a finite set of idx *)
let beal_ix_pi_group = new_definition
 `beal_ix_pi_group (J:idx->bool) (G:idx->(idx)group) =
    group(ixpi J (\j. group_carrier (G j)),
          ixfun J (\j. group_id (G j)),
          (\x. ixfun J (\j. group_inv (G j) (ixapp J x j))),
          (\x y. ixfun J (\j. group_mul (G j) (ixapp J x j) (ixapp J y j))))`;;

(* The group on the one point ixunit *)
let beal_ix_unit_group = new_definition
 `beal_ix_unit_group =
    group({ixunit},ixunit,(\x:idx. ixunit),(\(x:idx) (y:idx). ixunit))`;;

(* The functions from X to {Ixn 0,Ixn 1} with pointwise addition mod 2 *)
let beal_ix_bits_group = new_definition
 `beal_ix_bits_group (X:idx->bool) =
    group(ixpi X (\x. {Ixn 0,Ixn 1}),
          ixfun X (\x. Ixn 0),
          (\c:idx. c),
          (\c d. ixfun X (\x. if ixapp X c x = ixapp X d x
                              then Ixn 0 else Ixn 1)))`;;

(* The components of each group on codes *)
let BEAL_IX_PROD_GROUP_COMPONENTS = prove
 (`!G H. group_carrier (beal_ix_prod_group G H) =
           ixprod (group_carrier G) (group_carrier H) /\
         group_id (beal_ix_prod_group G H) =
           ixpair (group_id G) (group_id H) /\
         group_inv (beal_ix_prod_group G H) =
           (\p. ixpair (group_inv G (ixfst p)) (group_inv H (ixsnd p))) /\
         group_mul (beal_ix_prod_group G H) =
           (\p q. ixpair (group_mul G (ixfst p) (ixfst q))
                         (group_mul H (ixsnd p) (ixsnd q)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl beal_ix_prod_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM beal_ix_prod_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
      TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL;
             GROUP_INV; GROUP_ID; GROUP_MUL_LINV; GROUP_MUL_RINV];
    ASM_SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let BEAL_IX_PROD_GROUP = prove
 (`!G H. group_carrier (beal_ix_prod_group G H) =
           ixprod (group_carrier G) (group_carrier H) /\
         group_id (beal_ix_prod_group G H) =
           ixpair (group_id G) (group_id H) /\
         (!x y. x IN group_carrier G /\ y IN group_carrier H
                ==> group_inv (beal_ix_prod_group G H) (ixpair x y) =
                    ixpair (group_inv G x) (group_inv H y)) /\
         (!x y x' y'.
                x IN group_carrier G /\ y IN group_carrier H /\
                x' IN group_carrier G /\ y' IN group_carrier H
                ==> group_mul (beal_ix_prod_group G H)
                              (ixpair x y) (ixpair x' y') =
                    ixpair (group_mul G x x') (group_mul H y y')) /\
         (abelian_group G /\ abelian_group H
          ==> abelian_group (beal_ix_prod_group G H))`,
  ASM_SIMP_TAC[abelian_group; BEAL_IX_PROD_GROUP_COMPONENTS; TR_BASIC_IXPAIR;
    IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD]);;

let BEAL_IX_PI_GROUP_COMPONENTS = prove
 (`!J G. FINITE J
         ==> group_carrier (beal_ix_pi_group J G) =
               ixpi J (\j. group_carrier (G j)) /\
             group_id (beal_ix_pi_group J G) = ixfun J (\j. group_id (G j)) /\
             group_inv (beal_ix_pi_group J G) =
               (\x. ixfun J (\j. group_inv (G j) (ixapp J x j))) /\
             group_mul (beal_ix_pi_group J G) =
               (\x y. ixfun J (\j. group_mul (G j) (ixapp J x j)
                                                   (ixapp J y j)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl beal_ix_pi_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM beal_ix_pi_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPI] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_EQ;
                 TR_BASIC_IXAPP_IXFUN; GROUP_MUL_ASSOC; GROUP_MUL_LID;
                 GROUP_MUL_RID; GROUP_MUL; GROUP_INV; GROUP_ID;
                 GROUP_MUL_LINV; GROUP_MUL_RINV];
    ASM_SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let BEAL_IX_PI_GROUP = prove
 (`!J G. FINITE J
         ==> group_carrier (beal_ix_pi_group J G) =
               ixpi J (\j. group_carrier (G j)) /\
             group_id (beal_ix_pi_group J G) = ixfun J (\j. group_id (G j)) /\
             (!x j. x IN ixpi J (\j. group_carrier (G j)) /\ j IN J
                    ==> ixapp J (group_inv (beal_ix_pi_group J G) x) j =
                        group_inv (G j) (ixapp J x j)) /\
             (!x y j. x IN ixpi J (\j. group_carrier (G j)) /\
                      y IN ixpi J (\j. group_carrier (G j)) /\ j IN J
                      ==> ixapp J (group_mul (beal_ix_pi_group J G) x y) j =
                          group_mul (G j) (ixapp J x j) (ixapp J y j)) /\
             ((!j. j IN J ==> abelian_group (G j))
              ==> abelian_group (beal_ix_pi_group J G))`,
  ASM_SIMP_TAC[BEAL_IX_PI_GROUP_COMPONENTS; TR_BASIC_IXAPP_IXFUN; abelian_group;
    TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IN_IXPI]);;

let BEAL_IX_UNIT_GROUP = prove
 (`group_carrier beal_ix_unit_group = {ixunit} /\
   group_id beal_ix_unit_group = ixunit /\
   abelian_group beal_ix_unit_group`,
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(concl beal_ix_unit_group)))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM beal_ix_unit_group] THEN ASM_SMT_TAC[group_carrier; group_id;
    abelian_group]);;

let BEAL_IX_BITS_LEMMA = prove
 (`(!b. (if b then Ixn 0 else Ixn 1) IN {Ixn 0,Ixn 1}) /\
   (!a. a IN {Ixn 0,Ixn 1}
        ==> (if Ixn 0 = a then Ixn 0 else Ixn 1) = a /\
            (if a = Ixn 0 then Ixn 0 else Ixn 1) = a) /\
   (!a b c. a IN {Ixn 0,Ixn 1} /\ b IN {Ixn 0,Ixn 1} /\ c IN {Ixn 0,Ixn 1}
            ==> (if a = (if b = c then Ixn 0 else Ixn 1)
                 then Ixn 0 else Ixn 1) =
                (if (if a = b then Ixn 0 else Ixn 1) = c
                 then Ixn 0 else Ixn 1))`,
  ASM_SMT_TAC[]);;

let BEAL_IX_BITS_GROUP_COMPONENTS = prove
 (`!X. FINITE X
       ==> group_carrier (beal_ix_bits_group X) =
             ixpi X (\x. {Ixn 0,Ixn 1}) /\
           group_id (beal_ix_bits_group X) = ixfun X (\x. Ixn 0) /\
           group_inv (beal_ix_bits_group X) = (\c. c) /\
           group_mul (beal_ix_bits_group X) =
             (\c d. ixfun X (\x. if ixapp X c x = ixapp X d x
                                 then Ixn 0 else Ixn 1))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl beal_ix_bits_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM beal_ix_bits_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPI] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_EQ;
                 TR_BASIC_IXAPP_IXFUN; BEAL_IX_BITS_LEMMA] THEN
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let BEAL_IX_BITS_GROUP = prove
 (`!X. FINITE X
       ==> group_carrier (beal_ix_bits_group X) = ixpi X (\x. {Ixn 0,Ixn 1}) /\
           group_id (beal_ix_bits_group X) = ixfun X (\x. Ixn 0) /\
           abelian_group (beal_ix_bits_group X) /\
           FINITE (group_carrier (beal_ix_bits_group X))`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_IX_BITS_GROUP_COMPONENTS; abelian_group] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[EQ_SYM_EQ];
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; FINITE_INSERT; FINITE_EMPTY]]);;

type_invention_error := false;;
