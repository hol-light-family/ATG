(* ========================================================================= *)
(* Truncated Witt vectors of length s over a ring r: the ring                *)
(* abc_witt_w p s r, the slots, the quotient map from the full Witt          *)
(* vectors, the slotwise map of a ring homomorphism, the base slot, the      *)
(* Teichmuller lift, truncation to a shorter length and the filtration by    *)
(* vanishing initial slots.                                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - abc_witt_w p s r is a ring on sequences x:num->A: the slot j (j < s)    *)
(*   is x j, and the carrier is the set of sequences with values in the      *)
(*   carrier of r that vanish from s on. The addition                        *)
(*   and multiplication of slot j < s are the Witt addition and              *)
(*   multiplication polynomials witt_add_poly p j and witt_mul_poly p j of   *)
(*   FLT/wittvectors.ml and FLT/wittring.ml (integer polynomials             *)
(*   in the variables (T,i) for x i and (F,i) for y i), evaluated by         *)
(*   poly_extend; the negation is slotwise. The carrier and the operations   *)
(*   are given by ABC_WITT_W.                                                *)
(* - The prime 2 is excluded. The negation of Witt vectors is slotwise only  *)
(*   for odd p (the convention of FLT, whose Witt ring witt_ring is          *)
(*   stated for prime p and p distinct from 2), so all ring statements       *)
(*   assume prime p /\ ~(p = 2). The abc proof uses these rings only at      *)
(*   arbitrarily large primes.                                               *)
(* - The vector with the slot values f is abc_witt_w_mk r s f (the values    *)
(*   of f from s on are replaced by zero); vectors with the same slots       *)
(*   below s are equal (ABC_WITT_W_EXT).                                     *)
(* - The quotient map from the full Witt ring witt_ring p r of               *)
(*   FLT/wittring.ml is the truncation abc_witt_w_trunc r s, a ring          *)
(*   homomorphism (ABC_WITT_W_OF_FULL).                                      *)
(* - The slotwise map of f sends x to f o x (the convention of               *)
(*   RING_HOMOMORPHISM_WITT_MAP); it is a ring homomorphism for a ring       *)
(*   homomorphism f (ABC_WITT_W_MAP).                                        *)
(* - The base slot of x is x 0; the map is a ring homomorphism for s         *)
(*   nonzero (ABC_WITT_W_BASE).                                              *)
(* - The Teichmuller lift of a is abc_witt_w_teich r s a, the vector with    *)
(*   slot 0 equal to a and the other slots zero; its multiplicativity is     *)
(*   ABC_WITT_W_TEICH.                                                       *)
(* - Truncation to a shorter length t (t <= s) is abc_witt_w_trunc r t.      *)
(* - The filtration is abc_witt_w_starts r n x, the vanishing of the slots   *)
(*   below n (with no restriction to j < s: on the carrier the slots from s  *)
(*   on vanish).                                                             *)
(* Priority: num (slot indices).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
needs "FLT/wittring.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring of truncated Witt vectors.                                       *)
(* ------------------------------------------------------------------------- *)

let abc_witt_w = new_definition
 `abc_witt_w p s (r:A ring) =
    ring({x:num->A | (!j. x j IN ring_carrier r) /\
                     (!j. s <= j ==> x j = ring_0 r)},
         (\j:num. ring_0 r),
         (\j:num. if j = 0 /\ ~(s = 0) then ring_1 r else ring_0 r),
         (\(x:num->A) j. ring_neg r (x j)),
         (\(x:num->A) (y:num->A) j.
              if j < s
              then poly_extend (integer_ring,r) (ring_of_int r)
                     (\v. if FST v then x(SND v) else y(SND v))
                     (witt_add_poly p j)
              else ring_0 r),
         (\(x:num->A) (y:num->A) j.
              if j < s
              then poly_extend (integer_ring,r) (ring_of_int r)
                     (\v. if FST v then x(SND v) else y(SND v))
                     (witt_mul_poly p j)
              else ring_0 r))`;;
let ABC_WITT_W_PUSHFORWARD = prove
 (`!(r:C ring) (s:D->bool) z w n a m (e:C->D).
        IMAGE e (ring_carrier r) = s /\ e(ring_0 r) = z /\
        e(ring_1 r) = w /\
        (!x. x IN ring_carrier r ==> e(ring_neg r x) = n(e x)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> e(ring_add r x y) = a (e x) (e y)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> e(ring_mul r x y) = m (e x) (e y))
        ==> ring_operations(ring(s,z,w,n,a,m)) = (s,z,w,n,a,m)`,
  MATCH_ACCEPT_TAC WITT_RING_PUSHFORWARD);;

let ABC_WITT_W = prove
 (`!p s (r:A ring).
        prime p /\ ~(p = 2)
        ==> ring_carrier(abc_witt_w p s r) =
              {x:num->A | (!j. x j IN ring_carrier r) /\
                          (!j. s <= j ==> x j = ring_0 r)} /\
            ring_0(abc_witt_w p s r) = (\j. ring_0 r) /\
            ring_1(abc_witt_w p s r) =
              (\j. if j = 0 /\ ~(s = 0) then ring_1 r else ring_0 r) /\
            ring_neg(abc_witt_w p s r) = (\x j. ring_neg r (x j)) /\
            ring_add(abc_witt_w p s r) =
              (\x y j.
                 if j < s
                 then poly_extend (integer_ring,r) (ring_of_int r)
                        (\v. if FST v then x(SND v) else y(SND v))
                        (witt_add_poly p j)
                 else ring_0 r) /\
            ring_mul(abc_witt_w p s r) =
              (\x y j.
                 if j < s
                 then poly_extend (integer_ring,r) (ring_of_int r)
                        (\v. if FST v then x(SND v) else y(SND v))
                        (witt_mul_poly p j)
                 else ring_0 r)`,
  let opsplit = prove
   (`!(r:C ring) s z w n a m.
        ring_operations r = (s,z,w,n,a,m)
        ==> ring_carrier r = s /\ ring_0 r = z /\ ring_1 r = w /\
            ring_neg r = n /\ ring_add r = a /\ ring_mul r = m`,
    SIMP_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul]) in
  let slot th =
    REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) < s` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(BETA_RULE(ISPECL
     [`p:num`; `r:A ring`; `x:num->A`; `y:num->A`;
      `\j. if j < s then (x:num->A) j else ring_0 r`;
      `\j. if j < s then (y:num->A) j else ring_0 r`; `i:num`] th)) THEN
    ASM_SMT_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC opsplit THEN
  REWRITE_TAC[abc_witt_w] THEN
  MATCH_MP_TAC(INST_TYPE [`:num->A`,`:C`] ABC_WITT_W_PUSHFORWARD) THEN
  EXISTS_TAC `witt_ring p (r:A ring)` THEN
  EXISTS_TAC `\(x:num->A) j. if j < s then x j else ring_0 r` THEN
  ASM_SIMP_TAC[WITT_RING] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_0];
    REWRITE_TAC[COND_ID];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[RING_NEG_0];
    slot WITT_ADD_POLY_LOCAL;
    slot WITT_MUL_POLY_LOCAL]);;

let ABC_WITT_W_CARRIER = prove
 (`!p s (r:A ring) x.
        prime p /\ ~(p = 2)
        ==> (x IN ring_carrier(abc_witt_w p s r) <=>
             (!j. x j IN ring_carrier r) /\ (!j. s <= j ==> x j = ring_0 r))`,
  SIMP_TAC[ABC_WITT_W; IN_ELIM_THM]);;
let ABC_WITT_W_SLOT_IN_CARRIER = prove
 (`!p s (r:A ring) x j.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r)
        ==> x j IN ring_carrier r`,
  SMT_TAC[ABC_WITT_W_CARRIER]);;
let ABC_WITT_W_SLOT_GE = prove
 (`!p s (r:A ring) x j.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r) /\ s <= j
        ==> x j = ring_0 r`,
  SMT_TAC[ABC_WITT_W_CARRIER]);;
let ABC_WITT_W_EXT = prove
 (`!p s (r:A ring) x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s r) /\
        y IN ring_carrier(abc_witt_w p s r) /\
        (!j. j < s ==> x j = y j)
        ==> x = y`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; FUN_EQ_THM]);;

let ABC_WITT_W_SLOT_ONE = prove
 (`!p s (r:A ring) j.
        prime p /\ ~(p = 2)
        ==> ring_1(abc_witt_w p s r) j =
            if j = 0 /\ ~(s = 0) then ring_1 r else ring_0 r`,
  SIMP_TAC[ABC_WITT_W]);;

(* ------------------------------------------------------------------------- *)
(* The constructor from slot values.                                         *)
(* ------------------------------------------------------------------------- *)

let abc_witt_w_mk = new_definition
 `abc_witt_w_mk (r:A ring) s (f:num->A) =
        \j. if j < s then f j else ring_0 r`;;
let ABC_WITT_W_MK = prove
 (`!p s (r:A ring) f.
        prime p /\ ~(p = 2) /\ (!j. j < s ==> f j IN ring_carrier r)
        ==> abc_witt_w_mk r s f IN ring_carrier(abc_witt_w p s r)`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; abc_witt_w_mk; RING_0]);;
let ABC_WITT_W_SLOT_MK = prove
 (`!(r:A ring) s f j. j < s ==> abc_witt_w_mk r s f j = f j`,
  SIMP_TAC[abc_witt_w_mk]);;

(* ------------------------------------------------------------------------- *)
(* Truncation; the quotient map from the full Witt vectors.                  *)
(* ------------------------------------------------------------------------- *)

let abc_witt_w_trunc = new_definition
 `abc_witt_w_trunc (r:A ring) t (x:num->A) =
        \j. if j < t then x j else ring_0 r`;;

let ABC_WITT_W_OF_FULL = prove
 (`!p s (r:A ring).
        prime p /\ ~(p = 2)
        ==> ring_homomorphism(witt_ring p r,abc_witt_w p s r)
                             (abc_witt_w_trunc r s)`,
  let slot th =
    MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) < s` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(BETA_RULE(ISPECL
     [`p:num`; `r:A ring`; `x:num->A`; `y:num->A`;
      `\j. if j < s then (x:num->A) j else ring_0 r`;
      `\j. if j < s then (y:num->A) j else ring_0 r`; `i:num`] th)) THEN
    ASM_SMT_TAC[] in
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_homomorphism; ABC_WITT_W; WITT_RING; SUBSET;
               FORALL_IN_IMAGE; IN_ELIM_THM; abc_witt_w_trunc; FUN_EQ_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_0];
    REWRITE_TAC[COND_ID];
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_NEG_0];
    slot WITT_ADD_POLY_LOCAL;
    slot WITT_MUL_POLY_LOCAL]);;
let ABC_WITT_W_SLOT_OF_FULL = prove
 (`!(r:A ring) s x j. j < s ==> abc_witt_w_trunc r s x j = x j`,
  SIMP_TAC[abc_witt_w_trunc]);;
let ABC_WITT_W_CARRIER_TAC x =
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; x] ABC_WITT_W_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let ABC_WITT_W_TRUNC_ID = prove
 (`!p s (r:A ring) x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r)
        ==> abc_witt_w_trunc r s x = x`,
  REPEAT STRIP_TAC THEN ABC_WITT_W_CARRIER_TAC `x:num->A` THEN
  ASM_SMT_TAC[abc_witt_w_trunc; FUN_EQ_THM]);;

let ABC_WITT_W_IN_FULL = prove
 (`!p s (r:A ring) x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r)
        ==> x IN ring_carrier(witt_ring p r)`,
  REPEAT STRIP_TAC THEN ABC_WITT_W_CARRIER_TAC `x:num->A` THEN
  ASM_SIMP_TAC[WITT_RING; IN_ELIM_THM]);;

let ABC_WITT_W_TRUNC = prove
 (`!p s t (r:A ring).
        prime p /\ ~(p = 2) /\ t <= s
        ==> ring_homomorphism(abc_witt_w p s r,abc_witt_w p t r)
                             (abc_witt_w_trunc r t)`,
  let slot th =
    MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) < t` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(i:num) < s` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(BETA_RULE(ISPECL
     [`p:num`; `r:A ring`; `x:num->A`; `y:num->A`;
      `\j. if j < t then (x:num->A) j else ring_0 r`;
      `\j. if j < t then (y:num->A) j else ring_0 r`; `i:num`] th)) THEN
    ASM_SMT_TAC[] in
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_homomorphism; ABC_WITT_W; SUBSET;
               FORALL_IN_IMAGE; IN_ELIM_THM; abc_witt_w_trunc; FUN_EQ_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[COND_ID];
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_NEG_0];
    slot WITT_ADD_POLY_LOCAL;
    slot WITT_MUL_POLY_LOCAL]);;

(* ------------------------------------------------------------------------- *)
(* Slotwise maps and the base slot.                                          *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_W_MAP = prove
 (`!p s (r:A ring) (r':B ring) f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,r') f
        ==> ring_homomorphism(abc_witt_w p s r,abc_witt_w p s r')
                             (\x. f o x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_SIMP_TAC[ring_homomorphism; ABC_WITT_W; SUBSET;
               FORALL_IN_IMAGE; IN_ELIM_THM; FUN_EQ_THM; o_THM] THEN
  REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC WITT_ADD_POLY_HOMOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC WITT_MUL_POLY_HOMOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[]]);;

let ABC_WITT_W_BASE = prove
 (`!p s (r:A ring).
        prime p /\ ~(p = 2) /\ ~(s = 0)
        ==> ring_homomorphism(abc_witt_w p s r,r) (\x. x 0)`,
  ASM_SIMP_TAC[ring_homomorphism; ABC_WITT_W; SUBSET; FORALL_IN_IMAGE;
    IN_ELIM_THM; LE_1; WITT_ADD_POLY_0; WITT_MUL_POLY_0]);;

(* ------------------------------------------------------------------------- *)
(* The Teichmuller lift.                                                     *)
(* ------------------------------------------------------------------------- *)

let abc_witt_w_teich = new_definition
 `abc_witt_w_teich (r:A ring) s (a:A) =
        \j. if j = 0 /\ ~(s = 0) then a else ring_0 r`;;
let ABC_WITT_W_TEICH_TRUNC = prove
 (`!(r:A ring) s a.
        abc_witt_w_teich r s a = abc_witt_w_trunc r s (witt_teichmuller r a)`,
  ASM_SMT_TAC[abc_witt_w_teich; abc_witt_w_trunc; witt_teichmuller;
    FUN_EQ_THM]);;

let ABC_WITT_W_TEICH = prove
 (`!p s (r:A ring).
        prime p /\ ~(p = 2)
        ==> (!a. a IN ring_carrier r
                 ==> abc_witt_w_teich r s a IN ring_carrier(abc_witt_w p s r)) /\
            abc_witt_w_teich r s (ring_0 r) = ring_0(abc_witt_w p s r) /\
            abc_witt_w_teich r s (ring_1 r) = ring_1(abc_witt_w p s r) /\
            (!a b. a IN ring_carrier r /\ b IN ring_carrier r
                   ==> abc_witt_w_teich r s (ring_mul r a b) =
                       ring_mul (abc_witt_w p s r) (abc_witt_w_teich r s a)
                                (abc_witt_w_teich r s b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `s:num` o MATCH_MP (MESON[ABC_WITT_W_OF_FULL]
   `prime p /\ ~(p = 2)
    ==> !s. ring_homomorphism(witt_ring p r,abc_witt_w p s (r:A ring))
                             (abc_witt_w_trunc r s)`)) THEN
  ASM_SIMP_TAC[WITT_TEICHMULLER; ABC_WITT_W_TEICH_TRUNC; ring_homomorphism;
    SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Vanishing initial slots.                                                  *)
(* ------------------------------------------------------------------------- *)

let abc_witt_w_starts = new_definition
 `abc_witt_w_starts (r:A ring) n (x:num->A) <=>
        !j. j < n ==> x j = ring_0 r`;;
