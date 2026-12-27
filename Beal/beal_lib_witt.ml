(* ========================================================================= *)
(* TRUNCATED WITT VECTORS FOR EVERY PRIME, 2 included: the ring, the         *)
(* constructor from slot values, truncation, slotwise maps, the Teichmuller  *)
(* lift, single slots, the final slot, ghost components, and the late ghost  *)
(* map in a form that does not depend on the encoding of the quotients R/p,  *)
(* R/p^n.                                                                    *)
(*                                                                           *)
(* Encoding. The ring of the Witt vectors of length n is                     *)
(* beal_witt p n r : (num->C)ring over r:C ring (any type C): its carrier is *)
(* the set of the sequences x:num->C with all values in the carrier of r     *)
(* that are ring_0 r from n on; the slot j of x is x j with j < n. Sum and   *)
(* product are given below n by the Witt polynomials witt_add_poly p j and   *)
(* witt_mul_poly p j of FLT (defined for all primes), the negative is        *)
(* the product with the Witt vector -1 (the vector                           *)
(* rh_marginal_witt_packing_negone p r: (-1,-1,...) for p = 2, (-1,0,...)    *)
(* otherwise). Every ring statement has the hypothesis prime p; for other p  *)
(* the constant is junk.                                                     *)
(*                                                                           *)
(*   beal_witt p n r              the ring (BEAL_WITT)                       *)
(*   x j  (j < n)                 the slot j of x; x 0 (0 < n) is the base   *)
(*                                slot (BEAL_WITT_BASE)                      *)
(*   beal_witt_mk r n f           the vector with the slots f j, j < n       *)
(*                                (BEAL_WITT_MK)                             *)
(*   beal_witt_trunc r m          truncation to the length m, also from the  *)
(*                                full ring                                  *)
(*                                rh_marginal_witt_packing_full p r          *)
(*                                (BEAL_WITT_TRUNC, _OF_FULL)                *)
(*   beal_witt_map f              the slotwise map \j. f (x j)               *)
(*                                (BEAL_WITT_MAP)                            *)
(*   beal_witt_teich r n a        the Teichmuller lift of a                  *)
(*                                (BEAL_WITT_TEICH)                          *)
(*   beal_witt_starts r m x       x vanishes in the slots below m            *)
(*   beal_witt_single r n i a     the vector with a in the slot i            *)
(*   beal_witt_final r n a        the vector of length n + 1 with a in the   *)
(*                                slot n (BEAL_WITT_FINAL)                   *)
(*   beal_witt_ghost p r m x      the ghost component m of x                 *)
(*                                (BEAL_WITT_GHOST)                          *)
(*   beal_witt_late p r m f g     the late ghost map (BEAL_WITT_LATE)        *)
(* Further statements: BEAL_WITT_EXT (extensionality), BEAL_WITT_OF_DESC,    *)
(* BEAL_WITT_FINITE; the slots BEAL_WITT_SLOT_ZERO, _SLOT_MAP, _SLOT_TRUNC,  *)
(* _SLOT_FINAL; BEAL_WITT_TRUNC_SURJECTIVE, _MAP_SURJECTIVE;                 *)
(* BEAL_WITT_MAP_TEICH, _MAP_FINAL, _TRUNC_MAP, _TRUNC_TEICH, _TRUNC_TRUNC,  *)
(* _TRUNC_ID; BEAL_WITT_SLOT_TEICH_MUL, _SLOT_ADD_OF_STARTS;                 *)
(* BEAL_WITT_EXACT_FINAL; BEAL_WITT_GHOST_TRUNC, _GHOST_TEICH, _GHOST_MAP,   *)
(* _GHOST_DVD; BEAL_WITT_SLOT_P_POW, _P_POW_FINAL, _CAST_P_POW;              *)
(* BEAL_WITT_KER_LATE, _LATE_TRUNC, _LATE_TEICH, _TEICH_DVD_OF_REDUCTION.    *)
(*                                                                           *)
(* The shape Beal_shape_witt p n of Beal/beal_profile_shape.ml and its       *)
(* operations are built on this file: over r the group is                    *)
(* ring_additive_group (beal_witt p n r), the map of f is beal_witt_map f,   *)
(* the scaling by c is ring_mul (beal_witt p n r) (beal_witt_teich r n c),   *)
(* the dimension is n and the weight of the slot d is p EXP d. The laws of   *)
(* the scaling are BEAL_WITT_SLOT_TEICH_MUL (slots) and                      *)
(* BEAL_WITT_GHOST_TEICH_MUL (ghost components); the other laws are          *)
(* BEAL_WITT_MAP_FINAL, _GHOST_MAP, _TRUNC_MAP, _TRUNC_TEICH and ring laws.  *)
(* The shape Beal_shape_id in coordinate vectors is beal_witt p 1 r for any  *)
(* prime p (BEAL_WITT_LENGTH_1).                                             *)
(*                                                                           *)
(* Notes on the statements.                                                  *)
(* - Slot statements hold for ALL indices j (both sides are zero from n      *)
(*   on), unless j < n is written.                                           *)
(* - The ghost component is defined for every index m and every sequence;    *)
(*   it is a ring homomorphism on beal_witt p n r for m < n                  *)
(*   (BEAL_WITT_GHOST) and on the full ring for all m                        *)
(*   (BEAL_WITT_GHOST_FULL).                                                 *)
(* - The power p^i in the ring is written                                    *)
(*   ring_of_num (beal_witt p n r) (p EXP i) (RING_OF_NUM_EXP converts).     *)
(* - The late ghost map. The quotients R/p and R/p^n are not defined here.   *)
(*   The statements take ANY ring epimorphism f from r onto a ring s (for    *)
(*   R/p) whose kernel lies in p r, and ANY ring homomorphism g from r to a  *)
(*   ring t (for R/p^n) that kills p EXP n. The late ghost map from the      *)
(*   vectors of length n over R/p to R/p^n (n <= m + 1) is then              *)
(*   beal_witt_late p r m f g, the ghost component m of a slotwise lift      *)
(*   (chosen by @) followed by g: BEAL_WITT_LATE (a ring homomorphism),      *)
(*   BEAL_WITT_LATE_TRUNC, BEAL_WITT_LATE_TEICH; BEAL_WITT_LATE_EXISTS is    *)
(*   the statement without the constant. That a vector x reduces to zero     *)
(*   modulo p is written: p divides every slot of x (BEAL_WITT_KER_LATE,     *)
(*   BEAL_WITT_TEICH_DVD_OF_REDUCTION).                                      *)
(*                                                                           *)
(* Inputs: Beal/beal_lib_witt_a.ml (the slot formulas of the ring of all     *)
(* Witt vectors rh_marginal_witt_packing_full p r for every prime:           *)
(* BEAL_WITT_FULL_...), which loads Tensor/rh_marginal_witt_packing.ml (not  *)
(* in the prelude; with FLT/wittring.ml):                                    *)
(* RH_MARGINAL_WITT_PACKING_FULL, _FULL_MAP_HOM, _FULL_TEICH_MUL,            *)
(* _FULL_P_POW_CHAR, and the Witt polynomials with their ghost identities    *)
(* from FLT/wittvectors.ml and wittring.ml. ABC/abc_witt_vec.ml and          *)
(* ABC/abc_witt_basic.ml have the same theory for odd p on abc_witt_w; they  *)
(* are not loaded.                                                           *)
(* Method: every operation of beal_witt p n r is the truncation of the       *)
(* operation of the full ring (BEAL_WITT_OPS_FULL), and truncation is a ring *)
(* homomorphism from the full ring (BEAL_WITT_OF_FULL), so slot formulas are *)
(* transferred from the full ring and homomorphisms out of beal_witt p n r   *)
(* are built by BEAL_WITT_OF_DESC; the late map is the factorization of a    *)
(* ghost component through an epimorphism                                    *)
(* (RING_HOMOMORPHISM_EPIMORPHISM_FACTOR).                                   *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 73 of the 102 theorems of this file are kept. *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Tensor/rh_marginal_witt_packing.ml";;
needs "Beal/beal_lib_witt_a.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring of truncated Witt vectors.                                       *)
(* ------------------------------------------------------------------------- *)

(* The ring of the Witt vectors of length n over r *)
let beal_witt = new_definition
 `beal_witt (p:num) (n:num) (r:C ring) =
    ring({x:num->C | (!j. x j IN ring_carrier r) /\
                     (!j. n <= j ==> x j = ring_0 r)},
         (\j:num. ring_0 r),
         (\j:num. if j = 0 /\ ~(n = 0) then ring_1 r else ring_0 r),
         (\(x:num->C) (j:num).
              if j < n
              then poly_extend (integer_ring,r) (ring_of_int r)
                     (\v. if FST v
                          then rh_marginal_witt_packing_negone p r (SND v)
                          else x(SND v))
                     (witt_mul_poly p j)
              else ring_0 r),
         (\(x:num->C) (y:num->C) (j:num).
              if j < n
              then poly_extend (integer_ring,r) (ring_of_int r)
                     (\v. if FST v then x(SND v) else y(SND v))
                     (witt_add_poly p j)
              else ring_0 r),
         (\(x:num->C) (y:num->C) (j:num).
              if j < n
              then poly_extend (integer_ring,r) (ring_of_int r)
                     (\v. if FST v then x(SND v) else y(SND v))
                     (witt_mul_poly p j)
              else ring_0 r))`;;

(* The vector with the slots f j, j < n *)
let beal_witt_mk = new_definition
 `beal_witt_mk (r:C ring) (n:num) (f:num->C) =
        \j. if j < n then f j else ring_0 r`;;

(* Truncation to the length m (also from the full ring) *)
let beal_witt_trunc = new_definition
 `beal_witt_trunc (r:C ring) (m:num) (x:num->C) =
        \j. if j < m then x j else ring_0 r`;;

(* The slotwise map *)
let beal_witt_map = new_definition
 `beal_witt_map (f:C->E) (x:num->C) = \j. f (x j)`;;

let beal_witt_teich = new_definition
 `beal_witt_teich (r:C ring) (n:num) (a:C) =
        \j. if j = 0 /\ ~(n = 0) then a else ring_0 r`;;

(* The vector with a in the slot i (the index need not be below n) *)
let beal_witt_single = new_definition
 `beal_witt_single (r:C ring) (n:num) (i:num) (a:C) =
        \j. if j = i /\ j < n then a else ring_0 r`;;

(* The vector of length n + 1 with a in the slot n *)
let beal_witt_final = new_definition
 `beal_witt_final (r:C ring) (n:num) (a:C) =
        \j. if j = n then a else ring_0 r`;;

(* x vanishes in the slots below m *)
let beal_witt_starts = new_definition
 `beal_witt_starts (r:C ring) (m:num) (x:num->C) <=>
        !j. j < m ==> x j = ring_0 r`;;

(* The ghost component m *)
let beal_witt_ghost = new_definition
 `beal_witt_ghost (p:num) (r:C ring) (m:num) (x:num->C) =
        ring_sum r {i | i <= m}
          (\i. ring_mul r (ring_of_num r (p EXP i))
                 (ring_pow r (x i) (p EXP (m - i))))`;;

(* The late ghost map for f : r -> s (the reduction mod p) and g : r -> t    *)
(* (the reduction mod p^n): the ghost component m of a slotwise lift,        *)
(* followed by g.                                                            *)
let beal_witt_late = new_definition
 `beal_witt_late (p:num) (r:C ring) (m:num) (f:C->E) (g:C->G) (y:num->E) =
        g (beal_witt_ghost p r m
             (\i. @a. a IN ring_carrier r /\ f a = y i))`;;

(* ------------------------------------------------------------------------- *)
(* The ring structure, the carrier, extensionality.                          *)
(* ------------------------------------------------------------------------- *)

(* The operations of the ring *)
let BEAL_WITT = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p
        ==> ring_carrier(beal_witt p n r) =
              {x:num->C | (!j. x j IN ring_carrier r) /\
                          (!j. n <= j ==> x j = ring_0 r)} /\
            ring_0(beal_witt p n r) = (\j. ring_0 r) /\
            ring_1(beal_witt p n r) =
              (\j. if j = 0 /\ ~(n = 0) then ring_1 r else ring_0 r) /\
            ring_neg(beal_witt p n r) =
              (\x j. if j < n
                     then poly_extend (integer_ring,r) (ring_of_int r)
                            (\v. if FST v
                                 then rh_marginal_witt_packing_negone p r
                                        (SND v)
                                 else x(SND v))
                            (witt_mul_poly p j)
                     else ring_0 r) /\
            ring_add(beal_witt p n r) =
              (\x y j.
                 if j < n
                 then poly_extend (integer_ring,r) (ring_of_int r)
                        (\v. if FST v then x(SND v) else y(SND v))
                        (witt_add_poly p j)
                 else ring_0 r) /\
            ring_mul(beal_witt p n r) =
              (\x y j.
                 if j < n
                 then poly_extend (integer_ring,r) (ring_of_int r)
                        (\v. if FST v then x(SND v) else y(SND v))
                        (witt_mul_poly p j)
                 else ring_0 r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_MARGINAL_WITT_PACKING_OPSPLIT THEN
  ASM_SIMP_TAC[beal_witt; BEAL_WITT_FULL_TRUNC_RING]);;

let BEAL_WITT_CARRIER = prove
 (`!(p:num) (n:num) (r:C ring) x.
        prime p
        ==> (x IN ring_carrier(beal_witt p n r) <=>
             (!j. x j IN ring_carrier r) /\ (!j. n <= j ==> x j = ring_0 r))`,
  SIMP_TAC[BEAL_WITT; IN_ELIM_THM]);;

let BEAL_WITT_SLOT_IN_CARRIER = prove
 (`!(p:num) (n:num) (r:C ring) x (j:num).
        prime p /\ x IN ring_carrier(beal_witt p n r)
        ==> x j IN ring_carrier r`,
  SMT_TAC[BEAL_WITT_CARRIER]);;

let BEAL_WITT_SLOT_GE = prove
 (`!(p:num) (n:num) (r:C ring) x (j:num).
        prime p /\ x IN ring_carrier(beal_witt p n r) /\ n <= j
        ==> x j = ring_0 r`,
  SMT_TAC[BEAL_WITT_CARRIER]);;

let BEAL_WITT_EXT = prove
 (`!(p:num) (n:num) (r:C ring) x y.
        prime p /\
        x IN ring_carrier(beal_witt p n r) /\
        y IN ring_carrier(beal_witt p n r) /\
        (!j. j < n ==> x j = y j)
        ==> x = y`,
  ASM_SMT_TAC[BEAL_WITT_CARRIER; FUN_EQ_THM]);;

let BEAL_WITT_SLOT_ZERO = prove
 (`!(p:num) (n:num) (r:C ring) (j:num).
        prime p ==> ring_0(beal_witt p n r) j = ring_0 r`,
  SIMP_TAC[BEAL_WITT]);;

let BEAL_WITT_SLOT_ONE = prove
 (`!(p:num) (n:num) (r:C ring) (j:num).
        prime p
        ==> ring_1(beal_witt p n r) j =
            if j = 0 /\ ~(n = 0) then ring_1 r else ring_0 r`,
  SIMP_TAC[BEAL_WITT]);;

(* The operations are the truncations of those of the full ring *)
let BEAL_WITT_OPS_FULL = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p
        ==> ring_0(beal_witt p n r) =
            ring_0(rh_marginal_witt_packing_full p r) /\
            ring_1(beal_witt p n r) =
            beal_witt_trunc r n (ring_1(rh_marginal_witt_packing_full p r)) /\
            (!x. ring_neg(beal_witt p n r) x =
                 beal_witt_trunc r n
                   (ring_neg(rh_marginal_witt_packing_full p r) x)) /\
            (!x y. ring_add(beal_witt p n r) x y =
                   beal_witt_trunc r n
                     (ring_add(rh_marginal_witt_packing_full p r) x y)) /\
            (!x y. ring_mul(beal_witt p n r) x y =
                   beal_witt_trunc r n
                     (ring_mul(rh_marginal_witt_packing_full p r) x y))`,
  SIMP_TAC[BEAL_WITT; RH_MARGINAL_WITT_PACKING_FULL; beal_witt_trunc] THEN
  ASM_SMT_TAC[]);;

(* The carrier as a function space (for FINITE_FUNSPACE) *)
let BEAL_WITT_CARRIER_FUNSPACE = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p
        ==> ring_carrier(beal_witt p n r) =
            {x:num->C | (!j. j IN {j | j < n} ==> x j IN ring_carrier r) /\
                        (!j. ~(j IN {j | j < n}) ==> x j = ring_0 r)}`,
  SIMP_TAC[BEAL_WITT; EXTENSION; IN_ELIM_THM; NOT_LT] THEN
  ASM_SMT_TAC[RING_0]);;

(* The ring is finite if r is *)
let BEAL_WITT_FINITE = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p /\ FINITE(ring_carrier r)
        ==> FINITE(ring_carrier(beal_witt p n r))`,
  ASM_SIMP_TAC[BEAL_WITT_CARRIER_FUNSPACE; FINITE_FUNSPACE; FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* The constructor from slot values.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_MK = prove
 (`!(p:num) (n:num) (r:C ring) f.
        prime p /\ (!j. j < n ==> f j IN ring_carrier r)
        ==> beal_witt_mk r n f IN ring_carrier(beal_witt p n r)`,
  ASM_SMT_TAC[BEAL_WITT_CARRIER; beal_witt_mk; RING_0]);;

let BEAL_WITT_SLOT_MK = prove
 (`!(r:C ring) (n:num) f (j:num). j < n ==> beal_witt_mk r n f j = f j`,
  SIMP_TAC[beal_witt_mk]);;

(* ------------------------------------------------------------------------- *)
(* Truncation; the quotient map from the full Witt vectors.                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_SLOT_TRUNC = prove
 (`!(r:C ring) (m:num) x (j:num). j < m ==> beal_witt_trunc r m x j = x j`,
  SIMP_TAC[beal_witt_trunc]);;

let BEAL_WITT_TRUNC_IN_CARRIER = prove
 (`!(p:num) (m:num) (r:C ring) x.
        prime p /\ (!j. j < m ==> x j IN ring_carrier r)
        ==> beal_witt_trunc r m x IN ring_carrier(beal_witt p m r)`,
  ASM_SMT_TAC[BEAL_WITT_CARRIER; beal_witt_trunc; RING_0]);;

let BEAL_WITT_IN_FULL = prove
 (`!(p:num) (n:num) (r:C ring) x.
        prime p /\ x IN ring_carrier(beal_witt p n r)
        ==> x IN ring_carrier(rh_marginal_witt_packing_full p r)`,
  ASM_SMT_TAC[BEAL_WITT_CARRIER; BEAL_WITT_FULL_CARRIER]);;

let BEAL_WITT_TRUNC_ID = prove
 (`!(p:num) (n:num) (r:C ring) x.
        prime p /\ x IN ring_carrier(beal_witt p n r)
        ==> beal_witt_trunc r n x = x`,
  ASM_SMT_TAC[BEAL_WITT_CARRIER; beal_witt_trunc; FUN_EQ_THM]);;

let BEAL_WITT_TRUNC_TRUNC = prove
 (`!(r:C ring) (l:num) (m:num) x.
        l <= m
        ==> beal_witt_trunc r l (beal_witt_trunc r m x) =
            beal_witt_trunc r l x`,
  ASM_SMT_TAC[beal_witt_trunc; FUN_EQ_THM]);;

(* The quotient map from the ring of all Witt vectors *)
let BEAL_WITT_OF_FULL = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p
        ==> ring_homomorphism(rh_marginal_witt_packing_full p r,
                              beal_witt p n r)
                             (beal_witt_trunc r n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM; BEAL_WITT_OPS_FULL;
    BEAL_WITT_FULL_CARRIER; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WITT_TRUNC_IN_CARRIER];
    ASM_SMT_TAC[beal_witt_trunc; FUN_EQ_THM; BEAL_WITT_FULL_ADD_LOCAL];
    ASM_SMT_TAC[beal_witt_trunc; FUN_EQ_THM; BEAL_WITT_FULL_MUL_LOCAL]]);;

(* Descent: a map that is a ring homomorphism on the full ring is a ring     *)
(* homomorphism on the truncated vectors                                     *)
let BEAL_WITT_OF_DESC = prove
 (`!(p:num) (n:num) (r:C ring) (s:E ring) f g.
        prime p /\
        ring_homomorphism(rh_marginal_witt_packing_full p r,s) g /\
        (!x. x IN ring_carrier(rh_marginal_witt_packing_full p r)
             ==> f(beal_witt_trunc r n x) = g x)
        ==> ring_homomorphism(beal_witt p n r,s) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_HOMOMORPHISM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[BEAL_WITT_OPS_FULL; RING_1; RING_ADD; RING_MUL; BEAL_WITT_IN_FULL;
    BEAL_WITT_TRUNC_ID]);;

(* Truncation is a ring homomorphism *)
let BEAL_WITT_TRUNC = prove
 (`!(p:num) (n:num) (m:num) (r:C ring).
        prime p /\ m <= n
        ==> ring_homomorphism(beal_witt p n r,beal_witt p m r)
                             (beal_witt_trunc r m)`,
  ASM_SMT_TAC[BEAL_WITT_OF_DESC; BEAL_WITT_OF_FULL; BEAL_WITT_TRUNC_TRUNC]);;

let BEAL_WITT_TRUNC_SURJECTIVE = prove
 (`!(p:num) (n:num) (m:num) (r:C ring).
        prime p /\ m <= n
        ==> IMAGE (beal_witt_trunc r m) (ring_carrier(beal_witt p n r)) =
            ring_carrier(beal_witt p m r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_WITT_TRUNC) THEN
    ASM_SIMP_TAC[ring_homomorphism];
    ASM_SMT_TAC[IN_IMAGE; BEAL_WITT_TRUNC_ID; BEAL_WITT_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Slotwise maps and the base slot.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_SLOT_MAP = prove
 (`!(f:C->E) x (j:num). beal_witt_map f x j = f (x j)`,
  REWRITE_TAC[beal_witt_map]);;

let BEAL_WITT_TRUNC_MAP = prove
 (`!(r:C ring) (r':E ring) f (m:num) x.
        ring_homomorphism(r,r') f
        ==> beal_witt_trunc r' m (beal_witt_map f x) =
            beal_witt_map f (beal_witt_trunc r m x)`,
  ASM_SMT_TAC[beal_witt_trunc; beal_witt_map; FUN_EQ_THM; RING_HOMOMORPHISM_0]);;

(* The slotwise map of a ring homomorphism is a ring homomorphism *)
let BEAL_WITT_MAP = prove
 (`!(p:num) (n:num) (r:C ring) (r':E ring) f.
        prime p /\ ring_homomorphism(r,r') f
        ==> ring_homomorphism(beal_witt p n r,beal_witt p n r')
                             (beal_witt_map f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WITT_OF_DESC THEN
  EXISTS_TAC `beal_witt_trunc (r':E ring) n o (beal_witt_map (f:C->E))` THEN
  ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `rh_marginal_witt_packing_full p (r':E ring)` THEN
    ASM_SIMP_TAC[BEAL_WITT_OF_FULL] THEN
    SUBGOAL_THEN `beal_witt_map (f:C->E) = (\y i. f (y i))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_witt_map]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_FULL_MAP_HOM];
    ASM_SMT_TAC[BEAL_WITT_TRUNC_MAP]]);;

let BEAL_WITT_MAP_SURJECTIVE = prove
 (`!(p:num) (n:num) (r:C ring) (r':E ring) f.
        prime p /\ ring_epimorphism(r,r') f
        ==> ring_epimorphism(beal_witt p n r,beal_witt p n r')
                            (beal_witt_map f)`,
  REWRITE_TAC[ring_epimorphism] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[BEAL_WITT_MAP]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WITT_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:num->E` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j:num. ?a. a IN ring_carrier r /\ (f:C->E) a = y j`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_WITT_SLOT_IN_CARRIER; IN_IMAGE];
    REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beal_witt_mk (r:C ring) n g` THEN
  ASM_SMT_TAC[BEAL_WITT_MK; BEAL_WITT_EXT; RING_HOMOMORPHISM_IN_CARRIER;
    beal_witt_map; beal_witt_mk]);;

(* The base slot is a ring homomorphism *)
let BEAL_WITT_BASE = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p /\ ~(n = 0)
        ==> ring_homomorphism(beal_witt p n r,r) (\x. x 0)`,
  ASM_SIMP_TAC[RING_HOMOMORPHISM; BEAL_WITT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
    LE_1; WITT_ADD_POLY_0; WITT_MUL_POLY_0]);;

let BEAL_WITT_LENGTH_1 = prove
 (`!(p:num) (r:C ring).
        prime p ==> ring_isomorphism(beal_witt p 1 r,r) (\x. x 0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ISOMORPHISM; BEAL_WITT_BASE;
    ARITH_RULE `~(1 = 0)`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; BEAL_WITT_SLOT_IN_CARRIER];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `a:C` THEN DISCH_TAC THEN
      EXISTS_TAC `beal_witt_mk (r:C ring) 1 (\j:num. a)` THEN
      ASM_SMT_TAC[beal_witt_mk; BEAL_WITT_MK]];
    ASM_SMT_TAC[BEAL_WITT_EXT]]);;

(* ------------------------------------------------------------------------- *)
(* The Teichmuller lift.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_TEICH_FULL = prove
 (`!(r:C ring) (n:num) a.
        beal_witt_teich r n a =
        beal_witt_trunc r n (\j. if j = 0 then a else ring_0 r)`,
  ASM_SMT_TAC[beal_witt_teich; beal_witt_trunc; FUN_EQ_THM]);;

(* The Teichmuller lift is multiplicative and keeps 0 and 1 *)
let BEAL_WITT_TEICH = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p
        ==> (!a. a IN ring_carrier r
                 ==> beal_witt_teich r n a IN ring_carrier(beal_witt p n r)) /\
            beal_witt_teich r n (ring_0 r) = ring_0(beal_witt p n r) /\
            beal_witt_teich r n (ring_1 r) = ring_1(beal_witt p n r) /\
            (!a b. a IN ring_carrier r /\ b IN ring_carrier r
                   ==> beal_witt_teich r n (ring_mul r a b) =
                       ring_mul (beal_witt p n r) (beal_witt_teich r n a)
                                (beal_witt_teich r n b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WITT_TEICH_FULL; BEAL_WITT_TRUNC_IN_CARRIER; RING_0];
    ASM_SIMP_TAC[BEAL_WITT; beal_witt_teich; COND_ID];
    ASM_SIMP_TAC[BEAL_WITT; beal_witt_teich];
    ASM_SMT_TAC[BEAL_WITT_TEICH_FULL; BEAL_WITT_OF_FULL; RING_HOMOMORPHISM_MUL;
      BEAL_WITT_FULL_CARRIER; RH_MARGINAL_WITT_PACKING_FULL_TEICH_MUL; RING_0]]);;

let BEAL_WITT_MAP_TEICH = prove
 (`!(r:C ring) (r':E ring) f (n:num) a.
        ring_homomorphism(r,r') f
        ==> beal_witt_map f (beal_witt_teich r n a) =
            beal_witt_teich r' n (f a)`,
  ASM_SMT_TAC[beal_witt_map; beal_witt_teich; FUN_EQ_THM; RING_HOMOMORPHISM_0]);;

let BEAL_WITT_TRUNC_TEICH = prove
 (`!(r:C ring) (n:num) (m:num) a.
        m <= n
        ==> beal_witt_trunc r m (beal_witt_teich r n a) =
            beal_witt_teich r m a`,
  ASM_SMT_TAC[beal_witt_trunc; beal_witt_teich; FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* Single slots, Teichmuller multiplication.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_SINGLE_IN_CARRIER = prove
 (`!(p:num) (n:num) (r:C ring) (i:num) a.
        prime p /\ a IN ring_carrier r
        ==> beal_witt_single r n i a IN ring_carrier(beal_witt p n r)`,
  ASM_SMT_TAC[BEAL_WITT_CARRIER; beal_witt_single; RING_0]);;

(* Multiplication by a Teichmuller representative acts diagonally *)
let BEAL_WITT_SLOT_TEICH_MUL = prove
 (`!(p:num) (n:num) (r:C ring) a x (j:num).
        prime p /\ a IN ring_carrier r /\ x IN ring_carrier(beal_witt p n r)
        ==> ring_mul (beal_witt p n r) (beal_witt_teich r n a) x j =
            ring_mul r (ring_pow r a (p EXP j)) (x j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!j. (x:num->C) j IN ring_carrier r) /\ (!j. n <= j ==> x j = ring_0 r)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_WITT_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WITT_OPS_FULL; beal_witt_trunc] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL
     [`p:num`; `r:C ring`; `\i:num. if i = 0 then (a:C) else ring_0 r`;
      `x:num->C`; `beal_witt_teich (r:C ring) n a`; `x:num->C`; `j:num`]
     BEAL_WITT_FULL_MUL_LOCAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[beal_witt_teich] THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[BEAL_WITT_FULL_TEICH_MUL_SLOT];
    ASM_SMT_TAC[RING_MUL_RZERO; RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Vanishing initial slots.                                                  *)
(* ------------------------------------------------------------------------- *)

(* If one summand vanishes in the earlier slots, addition is ordinary on     *)
(* the given slot                                                            *)
let BEAL_WITT_SLOT_ADD_OF_STARTS = prove
 (`!(p:num) (n:num) (r:C ring) x y (i:num).
        prime p /\
        x IN ring_carrier(beal_witt p n r) /\
        y IN ring_carrier(beal_witt p n r) /\
        beal_witt_starts r i y
        ==> ring_add (beal_witt p n r) x y i = ring_add r (x i) (y i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WITT_OPS_FULL; beal_witt_trunc] THEN
  ASM_SMT_TAC[beal_witt_starts; BEAL_WITT_FULL_SLOT_ADD_OF_STARTS;
    RING_ADD_LZERO; BEAL_WITT_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The final slot.                                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_SLOT_FINAL = prove
 (`!(r:C ring) (n:num) a (j:num).
        beal_witt_final r n a j = if j = n then a else ring_0 r`,
  REWRITE_TAC[beal_witt_final]);;

let BEAL_WITT_FINAL_SINGLE = prove
 (`!(r:C ring) (n:num) a.
        beal_witt_final r n a = beal_witt_single r (n + 1) n a`,
  REWRITE_TAC[beal_witt_final; beal_witt_single;
    ARITH_RULE `j = n /\ j < n + 1 <=> j = n`]);;

let BEAL_WITT_FINAL_IN_CARRIER = prove
 (`!(p:num) (n:num) (r:C ring) a.
        prime p /\ a IN ring_carrier r
        ==> beal_witt_final r n a IN ring_carrier(beal_witt p (n + 1) r)`,
  ASM_SIMP_TAC[BEAL_WITT_FINAL_SINGLE; BEAL_WITT_SINGLE_IN_CARRIER]);;

let BEAL_WITT_FINAL_ZERO = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p
        ==> beal_witt_final r n (ring_0 r) = ring_0(beal_witt p (n + 1) r)`,
  SIMP_TAC[BEAL_WITT; beal_witt_final; COND_ID]);;

let BEAL_WITT_FINAL_ADD = prove
 (`!(p:num) (n:num) (r:C ring) a b.
        prime p /\ a IN ring_carrier r /\ b IN ring_carrier r
        ==> beal_witt_final r n (ring_add r a b) =
            ring_add (beal_witt p (n + 1) r) (beal_witt_final r n a)
                     (beal_witt_final r n b)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `(j:num) <= n` THENL
   [MP_TAC(ISPECL
     [`p:num`; `n + 1`; `r:C ring`; `beal_witt_final r n (a:C)`;
      `beal_witt_final r n (b:C)`; `j:num`] BEAL_WITT_SLOT_ADD_OF_STARTS) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[beal_witt_starts; beal_witt_final; BEAL_WITT_FINAL_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[beal_witt_final] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
    MP_TAC(ISPECL
     [`p:num`; `n + 1`; `r:C ring`;
      `ring_add (beal_witt p (n + 1) r) (beal_witt_final r n (a:C))
                (beal_witt_final r n b)`; `j:num`] BEAL_WITT_SLOT_GE) THEN
    ASM_SIMP_TAC[RING_ADD; BEAL_WITT_FINAL_IN_CARRIER] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[beal_witt_final] THEN ASM_SMT_TAC[]]);;

(* final is additive *)
let BEAL_WITT_FINAL = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p
        ==> group_homomorphism
              (ring_additive_group r,
               ring_additive_group(beal_witt p (n + 1) r))
              (beal_witt_final r n)`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
    BEAL_WITT_FINAL_IN_CARRIER; BEAL_WITT_FINAL_ADD]);;

let BEAL_WITT_MAP_FINAL = prove
 (`!(r:C ring) (r':E ring) f (n:num) a.
        ring_homomorphism(r,r') f
        ==> beal_witt_map f (beal_witt_final r n a) =
            beal_witt_final r' n (f a)`,
  ASM_SMT_TAC[beal_witt_map; beal_witt_final; FUN_EQ_THM; RING_HOMOMORPHISM_0]);;

(* The image of final is the kernel of the truncation *)
let BEAL_WITT_EXACT_FINAL = prove
 (`!(p:num) (n:num) (r:C ring) x.
        prime p /\ x IN ring_carrier(beal_witt p (n + 1) r)
        ==> (beal_witt_trunc r n x = ring_0(beal_witt p n r) <=>
             ?a. a IN ring_carrier r /\ x = beal_witt_final r n a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WITT; beal_witt_trunc; beal_witt_final; FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_WITT_CARRIER]);;

(* final is additive, so it commutes with natural multiples (used in         *)
(* Beal/beal_jets_tap.ml)                                                    *)
let BEAL_WITT_FINAL_OF_NUM_MUL = prove
 (`!(p:num) (n:num) (r:C ring) (k:num) a.
        prime p /\ a IN ring_carrier r
        ==> beal_witt_final r n (ring_mul r (ring_of_num r k) a) =
            ring_mul (beal_witt p (n + 1) r)
              (ring_of_num (beal_witt p (n + 1) r) k) (beal_witt_final r n a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_0; RING_MUL_LZERO; BEAL_WITT_FINAL_ZERO;
      BEAL_WITT_FINAL_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_of_num; RING_ADD_RDISTRIB; RING_OF_NUM; RING_1; RING_MUL_LID;
    BEAL_WITT_FINAL_ADD; RING_MUL; BEAL_WITT_FINAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Ghost components.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_WITT_GHOST_IN_CARRIER = prove
 (`!(p:num) (r:C ring) (m:num) x. beal_witt_ghost p r m x IN ring_carrier r`,
  REWRITE_TAC[beal_witt_ghost; RING_SUM]);;

(* The ghost components of the full ring are ring homomorphisms *)
let BEAL_WITT_GHOST_FULL = prove
 (`!(p:num) (r:C ring) (m:num).
        prime p
        ==> ring_homomorphism(rh_marginal_witt_packing_full p r,r)
                             (beal_witt_ghost p r m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WITT_FULL_GHOST) THEN
  ASM_SMT_TAC[FUN_EQ_THM; beal_witt_ghost]);;

let BEAL_WITT_GHOST_TRUNC = prove
 (`!(p:num) (r:C ring) (m:num) (n:num) x.
        m < n
        ==> beal_witt_ghost p r m (beal_witt_trunc r n x) =
            beal_witt_ghost p r m x`,
  ASM_SMT_TAC[beal_witt_ghost; RING_SUM_EQ; beal_witt_trunc]);;

(* The ghost component m is a ring homomorphism for m < n *)
let BEAL_WITT_GHOST = prove
 (`!(p:num) (n:num) (r:C ring) (m:num).
        prime p /\ m < n
        ==> ring_homomorphism(beal_witt p n r,r) (beal_witt_ghost p r m)`,
  ASM_SMT_TAC[BEAL_WITT_OF_DESC; BEAL_WITT_GHOST_FULL; BEAL_WITT_GHOST_TRUNC]);;

let BEAL_WITT_GHOST_TEICH = prove
 (`!(p:num) (n:num) (r:C ring) (m:num) a.
        prime p /\ ~(n = 0) /\ a IN ring_carrier r
        ==> beal_witt_ghost p r m (beal_witt_teich r n a) =
            ring_pow r a (p EXP m)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_witt_ghost; beal_witt_teich] THEN
  MATCH_MP_TAC WITT_GHOST_TEICHMULLER THEN ASM_SIMP_TAC[PRIME_IMP_NZ]);;

let BEAL_WITT_GHOST_MAP = prove
 (`!(p:num) (r:C ring) (r':E ring) f (m:num) x.
        ring_homomorphism(r,r') f /\ (!i. x i IN ring_carrier r)
        ==> beal_witt_ghost p r' m (beal_witt_map f x) =
            f (beal_witt_ghost p r m x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_witt_ghost; beal_witt_map] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_WITT_GHOST]);;

(* p divides x 0 ^ (p ^ m) - (the ghost component m of x) *)
let BEAL_WITT_GHOST_DVD = prove
 (`!(p:num) (r:C ring) (m:num) x.
        (!i. x i IN ring_carrier r)
        ==> ring_divides r (ring_of_num r p)
              (ring_sub r (ring_pow r (x 0) (p EXP m))
                          (beal_witt_ghost p r m x))`,
  REWRITE_TAC[beal_witt_ghost; BEAL_WITT_FULL_GHOST_DVD]);;

(* ghost (teich c * x) = c^(p^m) * ghost x *)
let BEAL_WITT_GHOST_TEICH_MUL = prove
 (`!(p:num) (n:num) (r:C ring) (m:num) c x.
        prime p /\ m < n /\ c IN ring_carrier r /\
        x IN ring_carrier(beal_witt p n r)
        ==> beal_witt_ghost p r m
              (ring_mul (beal_witt p n r) (beal_witt_teich r n c) x) =
            ring_mul r (ring_pow r c (p EXP m)) (beal_witt_ghost p r m x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WITT_GHOST) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; BEAL_WITT_TEICH; BEAL_WITT_GHOST_TEICH]);;

(* ------------------------------------------------------------------------- *)
(* Powers of p when p = 0 in r.                                              *)
(* ------------------------------------------------------------------------- *)

(* p x = V (F x) in characteristic p, iterated *)
let BEAL_WITT_SLOT_P_POW_MUL = prove
 (`!(p:num) (n:num) (r:C ring) x (k:num) (j:num).
        prime p /\ ring_char r = p /\
        x IN ring_carrier(beal_witt p n r) /\ j < n
        ==> ring_mul (beal_witt p n r)
              (ring_of_num (beal_witt p n r) (p EXP k)) x j =
            if j < k then ring_0 r else ring_pow r (x (j - k)) (p EXP k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WITT_OF_FULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`ring_of_num (rh_marginal_witt_packing_full p (r:C ring)) (p EXP k)`;
    `x:num->C`] o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  ASM_SIMP_TAC[RING_OF_NUM; BEAL_WITT_TRUNC_ID; BEAL_WITT_IN_FULL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[BEAL_WITT_SLOT_TRUNC; RH_MARGINAL_WITT_PACKING_FULL_P_POW_CHAR;
    BEAL_WITT_SLOT_IN_CARRIER]);;

let BEAL_WITT_SLOT_P_POW = prove
 (`!(p:num) (n:num) (r:C ring) (i:num) (j:num).
        prime p /\ ring_of_num r p = ring_0 r /\ j < n
        ==> ring_of_num (beal_witt p n r) (p EXP i) j =
            if j = i then ring_1 r else ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (beal_witt p n r) (p EXP i) IN
    ring_carrier (beal_witt p n (r:C ring))`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  ASM_CASES_TAC `trivial_ring (r:C ring)` THENL
   [ASM_SMT_TAC[trivial_ring; RING_1; BEAL_WITT_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `n:num`; `r:C ring`; `ring_1(beal_witt p n (r:C ring))`;
    `i:num`; `j:num`] BEAL_WITT_SLOT_P_POW_MUL) THEN
  ASM_SMT_TAC[RING_1; RING_MUL_RID; BEAL_WITT_SLOT_ONE; RING_POW_ONE;
    RING_POW_ZERO; EXP_EQ_0; PRIME_IMP_NZ; RING_OF_NUM_EQ_0; prime;
      RING_CHAR_EQ_1]);;

let BEAL_WITT_P_POW_FINAL = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p /\ ring_of_num r p = ring_0 r
        ==> ring_of_num (beal_witt p (n + 1) r) (p EXP n) =
            beal_witt_final r n (ring_1 r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WITT_EXT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `n + 1`; `r:C ring`] THEN
  ASM_SIMP_TAC[RING_OF_NUM; BEAL_WITT_FINAL_IN_CARRIER; RING_1;
               BEAL_WITT_SLOT_P_POW; beal_witt_final]);;

let BEAL_WITT_CAST_P_POW = prove
 (`!(p:num) (n:num) (r:C ring).
        prime p /\ ring_of_num r p = ring_0 r
        ==> ring_of_num (beal_witt p n r) (p EXP n) = ring_0(beal_witt p n r)`,
  ASM_SMT_TAC[BEAL_WITT_EXT; RING_OF_NUM; RING_0; BEAL_WITT_SLOT_P_POW;
    BEAL_WITT_SLOT_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* The late ghost map W_n(R/p) -> R/p^n.                                     *)
(* ------------------------------------------------------------------------- *)

(* If p divides the slots below n, p^n divides the ghost component m, for    *)
(* n <= m + 1                                                                *)
let BEAL_WITT_KER_LATE = prove
 (`!(p:num) (n:num) (m:num) (r:C ring) x.
        prime p /\ n <= m + 1 /\ (!i. x i IN ring_carrier r) /\
        (!i. i < n ==> ring_divides r (ring_of_num r p) (x i))
        ==> ring_divides r (ring_of_num r (p EXP n)) (beal_witt_ghost p r m x)`,
  REWRITE_TAC[beal_witt_ghost; BEAL_WITT_FULL_KER_LATE]);;

(* The descent, without the constant: f is the reduction mod p, g the        *)
(* reduction mod p^n                                                         *)
let BEAL_WITT_LATE_EXISTS = prove
 (`!(p:num) (n:num) (m:num) (r:C ring) (s:E ring) (t:G ring) f g.
        prime p /\ n <= m + 1 /\
        ring_epimorphism(r,s) f /\ ring_homomorphism(r,t) g /\
        (!a. a IN ring_carrier r /\ f a = ring_0 s
             ==> ring_divides r (ring_of_num r p) a) /\
        g(ring_of_num r (p EXP n)) = ring_0 t
        ==> ?h. ring_homomorphism(beal_witt p n s,t) h /\
                !x. x IN ring_carrier(beal_witt p (m + 1) r)
                    ==> h(beal_witt_map f (beal_witt_trunc r n x)) =
                        g(beal_witt_ghost p r m x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EPIMORPHISM_FACTOR THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x:num->C. beal_witt_map (f:C->E) (beal_witt_trunc r n x)) =
      beal_witt_map f o beal_witt_trunc r n`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_EPIMORPHISM_COMPOSE THEN
    EXISTS_TAC `beal_witt p n (r:C ring)` THEN
    ASM_SMT_TAC[BEAL_WITT_MAP_SURJECTIVE; ring_epimorphism; BEAL_WITT_TRUNC;
      BEAL_WITT_TRUNC_SURJECTIVE];
    SUBGOAL_THEN
     `(\x:num->C. (g:C->G) (beal_witt_ghost p r m x)) =
      g o beal_witt_ghost p r m`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `r:C ring` THEN ASM_SMT_TAC[BEAL_WITT_GHOST];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `x:num->C` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i:num. (x:num->C) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WITT_SLOT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WITT_KER_LATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `beal_witt_map (f:C->E) (beal_witt_trunc r n x) =
      ring_0 (beal_witt p n s)` THEN
    ASM_SIMP_TAC[BEAL_WITT; beal_witt_map; beal_witt_trunc; FUN_EQ_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_divides; RING_HOMOMORPHISM_MUL; RING_MUL_LZERO;
    RING_HOMOMORPHISM_IN_CARRIER]);;

(* The two laws of the constant together: on the carrier it is the map of   *)
(* BEAL_WITT_LATE_EXISTS                                                     *)
let BEAL_WITT_LATE_LEMMA = prove
 (`!(p:num) (n:num) (m:num) (r:C ring) (s:E ring) (t:G ring) f g.
        prime p /\ n <= m + 1 /\
        ring_epimorphism(r,s) f /\ ring_homomorphism(r,t) g /\
        (!a. a IN ring_carrier r /\ f a = ring_0 s
             ==> ring_divides r (ring_of_num r p) a) /\
        g(ring_of_num r (p EXP n)) = ring_0 t
        ==> ring_homomorphism(beal_witt p n s,t) (beal_witt_late p r m f g) /\
            (!x. x IN ring_carrier(beal_witt p (m + 1) r)
                 ==> beal_witt_late p r m f g
                       (beal_witt_map f (beal_witt_trunc r n x)) =
                     g(beal_witt_ghost p r m x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WITT_LATE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(num->E)->G` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN
   `!y:num->E. y IN ring_carrier(beal_witt p n s)
               ==> beal_witt_late p (r:C ring) m f (g:C->G) y = h y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:num->E` THEN DISCH_TAC THEN REWRITE_TAC[beal_witt_late] THEN
    ABBREV_TAC
     `X = \i:num. @a:C. a IN ring_carrier r /\ (f:C->E) a = y i` THEN
    SUBGOAL_THEN
     `!i:num. (X:num->C) i IN ring_carrier r /\ (f:C->E) (X i) = y i`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_WITT_SLOT_IN_CARRIER; IN_IMAGE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `beal_witt_trunc (r:C ring) (m + 1) X`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC BEAL_WITT_TRUNC_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_WITT_TRUNC_TRUNC; BEAL_WITT_GHOST_TRUNC;
                 ARITH_RULE `m < m + 1`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[FUN_EQ_THM; beal_witt_map; beal_witt_trunc; RING_HOMOMORPHISM_0;
      BEAL_WITT_SLOT_GE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_EQ];
    X_GEN_TAC `x:num->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `beal_witt_trunc r n (x:num->C) IN ring_carrier(beal_witt p n r)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `beal_witt p (m + 1) (r:C ring)` THEN
      ASM_SIMP_TAC[BEAL_WITT_TRUNC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `beal_witt_map (f:C->E) (beal_witt_trunc r n x) IN
      ring_carrier(beal_witt p n s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `beal_witt p n (r:C ring)` THEN
      ASM_SIMP_TAC[BEAL_WITT_MAP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* The late ghost map is a ring homomorphism *)
let BEAL_WITT_LATE = prove
 (`!(p:num) (n:num) (m:num) (r:C ring) (s:E ring) (t:G ring) f g.
        prime p /\ n <= m + 1 /\
        ring_epimorphism(r,s) f /\ ring_homomorphism(r,t) g /\
        (!a. a IN ring_carrier r /\ f a = ring_0 s
             ==> ring_divides r (ring_of_num r p) a) /\
        g(ring_of_num r (p EXP n)) = ring_0 t
        ==> ring_homomorphism(beal_witt p n s,t) (beal_witt_late p r m f g)`,
  ASM_SIMP_TAC[BEAL_WITT_LATE_LEMMA]);;

let BEAL_WITT_LATE_TRUNC = prove
 (`!(p:num) (n:num) (m:num) (r:C ring) (s:E ring) (t:G ring) f g x.
        prime p /\ n <= m + 1 /\
        ring_epimorphism(r,s) f /\ ring_homomorphism(r,t) g /\
        (!a. a IN ring_carrier r /\ f a = ring_0 s
             ==> ring_divides r (ring_of_num r p) a) /\
        g(ring_of_num r (p EXP n)) = ring_0 t /\
        x IN ring_carrier(beal_witt p (m + 1) r)
        ==> beal_witt_late p r m f g
              (beal_witt_map f (beal_witt_trunc r n x)) =
            g(beal_witt_ghost p r m x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WITT_LATE_LEMMA) THEN
  ASM_SIMP_TAC[]);;

let BEAL_WITT_LATE_TEICH = prove
 (`!(p:num) (n:num) (m:num) (r:C ring) (s:E ring) (t:G ring) f g a.
        prime p /\ n <= m + 1 /\
        ring_epimorphism(r,s) f /\ ring_homomorphism(r,t) g /\
        (!a. a IN ring_carrier r /\ f a = ring_0 s
             ==> ring_divides r (ring_of_num r p) a) /\
        g(ring_of_num r (p EXP n)) = ring_0 t /\
        a IN ring_carrier r
        ==> beal_witt_late p r m f g (beal_witt_teich s n (f a)) =
            g(ring_pow r a (p EXP m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `n:num`; `m:num`; `r:C ring`; `s:E ring`; `t:G ring`;
    `f:C->E`; `g:C->G`; `beal_witt_teich (r:C ring) (m + 1) a`]
   BEAL_WITT_LATE_TRUNC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  ASM_SIMP_TAC[BEAL_WITT_MAP_TEICH; BEAL_WITT_TEICH; BEAL_WITT_TRUNC_TEICH;
    BEAL_WITT_GHOST_TEICH; ARITH_RULE `~(m + 1 = 0)`]);;

(* A vector whose slot i is divisible by a^(p^i) is divisible by teich a *)
let BEAL_WITT_TEICH_DVD = prove
 (`!(p:num) (n:num) (r:C ring) a x.
        prime p /\ a IN ring_carrier r /\
        x IN ring_carrier(beal_witt p n r) /\
        (!i. i < n ==> ring_divides r (ring_pow r a (p EXP i)) (x i))
        ==> ring_divides (beal_witt p n r) (beal_witt_teich r n a) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?c:num->C. !i. i < n
                   ==> c i IN ring_carrier r /\
                       x i = ring_mul r (ring_pow r a (p EXP i)) (c i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[ring_divides];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_divides; BEAL_WITT_TEICH] THEN
  EXISTS_TAC `beal_witt_mk (r:C ring) n c` THEN
  ASM_SIMP_TAC[BEAL_WITT_MK] THEN MATCH_MP_TAC BEAL_WITT_EXT THEN
  ASM_SMT_TAC[RING_MUL; BEAL_WITT_SLOT_TEICH_MUL; BEAL_WITT_SLOT_MK;
    BEAL_WITT_TEICH; BEAL_WITT_MK]);;

let BEAL_WITT_TEICH_DVD_OF_REDUCTION = prove
 (`!(p:num) (n:num) (r:C ring) a x.
        prime p /\ a IN ring_carrier r /\
        ring_divides r (ring_pow r a (p EXP n)) (ring_of_num r p) /\
        x IN ring_carrier(beal_witt p n r) /\
        (!i. i < n ==> ring_divides r (ring_of_num r p) (x i))
        ==> ring_divides (beal_witt p n r) (beal_witt_teich r n a) x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WITT_TEICH_DVD THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  TRANS_TAC RING_DIVIDES_TRANS `ring_of_num (r:C ring) p` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_DIVIDES_TRANS THEN
  EXISTS_TAC `ring_pow r (a:C) (p EXP n)` THEN ASM_SMT_TAC[RING_DIVIDES_POW_LE;
    LE_EXP; PRIME_IMP_NZ]);;

type_invention_error := false;;
