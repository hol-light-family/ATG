(* ========================================================================= *)
(* Cosets and normal forms (paper, section 6, lemma "Normal form"). For a    *)
(* unitriangular matrix g whose entries are length-s Witt vectors over a     *)
(* ring R: exposed (the step-n entries have slots below n) and hidden (the   *)
(* step-n entries start at slot n); g = (N g) (tail g) with N g exposed and  *)
(* tail g hidden (ABC_DECODER_NORMAL_FORM_FACTOR), uniquely                  *)
(* (ABC_DECODER_NORMAL_FORM_N_UNIQUE); in characteristic p, multiplying on   *)
(* the right by a hidden matrix preserves N                                  *)
(* (ABC_DECODER_NORMAL_FORM_N_MUL_RIGHT). Coordinates and exposed matrices   *)
(* from coordinates on the exposed locus, with functoriality.                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Witt vectors as in ABC/abc_witt_vec.ml: the Witt ring is                *)
(*   abc_witt_w p s r on sequences num->A; the slot j of x is x j with       *)
(*   j < s, the Witt vector of a sequence is abc_witt_w_mk r s, that x       *)
(*   starts at the slot n is abc_witt_w_starts r n x, a map f applied to a   *)
(*   Witt vector is composition with f. Every statement using the ring       *)
(*   structure assumes prime p and ~(p = 2) (the Witt vectors form a ring    *)
(*   only for odd primes); characteristic p is ring_char r = p.              *)
(* - The unitriangular group over the Witt ring is                           *)
(*   abc_decoder_g s (abc_witt_w p s r); its elements are matrices           *)
(*   num->num->num->A. The group, the roots and their steps are those of     *)
(*   ABC/abc_decoder_group_defs.ml; abc_decoder_root_mid,                    *)
(*   abc_decoder_root_left, abc_decoder_root_right those of                  *)
(*   ABC/abc_decoder_root.ml; slots as in ABC/abc_decoder_slot_defs.ml.      *)
(* - Exposed and hidden are abc_decoder_normal_form_is_l r s and             *)
(*   abc_decoder_normal_form_is_h r s (conditions on the entries at roots    *)
(*   and the slots j < s); the parts of a Witt vector below the slot n and   *)
(*   from the slot n on are abc_decoder_normal_form_lo r s n and             *)
(*   abc_decoder_normal_form_hi r s n.                                       *)
(* - The recursion of the factorization is                                   *)
(*   abc_decoder_normal_form_splice p s r g rt. It is a recursion on the     *)
(*   step of the root, defined through the iteration                         *)
(*   abc_decoder_normal_form_splice_iter p s r g n (n steps of the           *)
(*   recursion), evaluated at n = abc_decoder_root_step rt (more steps give  *)
(*   the same value: ABC_DECODER_NORMAL_FORM_SPLICE_ITER_STABLE); its        *)
(*   unfolding holds at every root (ABC_DECODER_NORMAL_FORM_SPLICE_EQ). The  *)
(*   sum in it is ring_sum over abc_decoder_root_mid rt in the Witt ring.    *)
(* - N and tail are abc_decoder_normal_form_n p s r and                      *)
(*   abc_decoder_normal_form_tail p s r; the coordinates of a matrix are     *)
(*   abc_decoder_normal_form_coords g and the exposed matrix with given      *)
(*   coordinates is abc_decoder_normal_form_cell p s r x (the coordinates on *)
(*   the slots, x:(num#num)#num->A, values at slots used). The map of        *)
(*   matrices induced by a ring homomorphism f from r to r' is               *)
(*   oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1).               *)
(* - The typing is explicit: matrices in                                     *)
(*   group_carrier(abc_decoder_g s (abc_witt_w p s r)), Witt vectors in      *)
(*   ring_carrier(abc_witt_w p s r), coordinates x v in ring_carrier r for   *)
(*   slots v.                                                                *)
(* Priority: num (slot indices).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 50 of the 53 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_decoder_group.ml";;
needs "ABC/abc_decoder_slot_defs.ml";;
needs "ABC/abc_witt_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Exposed and hidden matrices.                                              *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_normal_form_is_l = new_definition
 `abc_decoder_normal_form_is_l (r:A ring) (s:num) (l:num->num->num->A) <=>
        !rt j. rt IN abc_decoder_root s /\ j < s /\
               abc_decoder_root_step rt <= j
               ==> abc_decoder_entry l rt j = ring_0 r`;;

let abc_decoder_normal_form_is_h = new_definition
 `abc_decoder_normal_form_is_h (r:A ring) (s:num) (h:num->num->num->A) <=>
        !rt. rt IN abc_decoder_root s
             ==> abc_witt_w_starts r (abc_decoder_root_step rt)
                                   (abc_decoder_entry h rt)`;;

let ABC_DECODER_NORMAL_FORM_IS_L_CENTRAL_MUL = prove
 (`!p s (r:A ring) l y.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\
        l IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        y IN ring_carrier(abc_witt_w p s r) /\
        abc_decoder_normal_form_is_l r s l
        ==> abc_decoder_normal_form_is_l r s
              (group_mul(abc_decoder_g s (abc_witt_w p s r))
                 (abc_decoder_central (abc_witt_w p s r) s y) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_decoder_normal_form_is_l] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_CENTRAL_MUL] THEN
  ASM_SMT_TAC[ABC_DECODER_ROOT_STEP_TOP; RING_ADD_LZERO;
    ABC_DECODER_ENTRY_IN_CARRIER]);;

let ABC_DECODER_NORMAL_FORM_IS_H_SIMPLE = prove
 (`!p s (r:A ring) i x.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ i < s /\
        x IN ring_carrier(abc_witt_w p s r) /\ x 0 = ring_0 r
        ==> abc_decoder_normal_form_is_h r s
              (abc_decoder_simple (abc_witt_w p s r) s i x)`,
  ASM_SMT_TAC[abc_decoder_normal_form_is_h; ABC_DECODER_ENTRY_SIMPLE;
    ABC_DECODER_ROOT_STEP_SIMPLE; ABC_WITT_W_STARTS_ONE_IFF;
    ABC_WITT_W_STARTS_ZERO]);;

let ABC_DECODER_NORMAL_FORM_ENTRY_W = prove
 (`!p s (r:A ring) g rt.
        g IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        rt IN abc_decoder_root s
        ==> abc_decoder_entry g rt IN ring_carrier(abc_witt_w p s r)`,
  MESON_TAC[ABC_DECODER_ENTRY_IN_CARRIER]);;

let ABC_DECODER_NORMAL_FORM_IS_H_MUL = prove
 (`!p s (r:A ring) h1 h2.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        h1 IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        h2 IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        abc_decoder_normal_form_is_h r s h1 /\
        abc_decoder_normal_form_is_h r s h2
        ==> abc_decoder_normal_form_is_h r s
              (group_mul(abc_decoder_g s (abc_witt_w p s r)) h1 h2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_decoder_normal_form_is_h] THEN
  ASM_SMT_TAC[ABC_DECODER_ENTRY_MUL; ABC_WITT_W_STARTS_ADD; RING_ADD; RING_SUM;
    ABC_DECODER_NORMAL_FORM_ENTRY_W; ABC_WITT_W_STARTS_SUM;
    FINITE_ABC_DECODER_ROOT_MID; ABC_DECODER_ROOT_LEFT_IN;
    ABC_DECODER_ROOT_RIGHT_IN; RING_MUL; ABC_DECODER_ROOT_STEP_ADD;
    ABC_WITT_W_STARTS_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Slot splitting.                                                           *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_normal_form_lo = new_definition
 `abc_decoder_normal_form_lo (r:A ring) (s:num) (n:num) (x:num->A) =
        abc_witt_w_mk r s (\j. if j < n then x j else ring_0 r)`;;

let abc_decoder_normal_form_hi = new_definition
 `abc_decoder_normal_form_hi (r:A ring) (s:num) (n:num) (x:num->A) =
        abc_witt_w_mk r s (\j. if j < n then ring_0 r else x j)`;;

let ABC_DECODER_NORMAL_FORM_SLOT_LO = prove
 (`!(r:A ring) s n x j.
        j < s
        ==> abc_decoder_normal_form_lo r s n x j =
            if j < n then x j else ring_0 r`,
  SIMP_TAC[abc_decoder_normal_form_lo; abc_witt_w_mk]);;

let ABC_DECODER_NORMAL_FORM_SLOT_HI = prove
 (`!(r:A ring) s n x j.
        j < s
        ==> abc_decoder_normal_form_hi r s n x j =
            if j < n then ring_0 r else x j`,
  SIMP_TAC[abc_decoder_normal_form_hi; abc_witt_w_mk]);;

let ABC_DECODER_NORMAL_FORM_LO_IN = prove
 (`!p s (r:A ring) n x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r)
        ==> abc_decoder_normal_form_lo r s n x IN ring_carrier(abc_witt_w p s
            r)`,
  ASM_SMT_TAC[abc_decoder_normal_form_lo; ABC_WITT_W_MK;
    ABC_WITT_W_SLOT_IN_CARRIER; RING_0]);;

let ABC_DECODER_NORMAL_FORM_HI_IN = prove
 (`!p s (r:A ring) n x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r)
        ==> abc_decoder_normal_form_hi r s n x IN ring_carrier(abc_witt_w p s
            r)`,
  ASM_SMT_TAC[abc_decoder_normal_form_hi; ABC_WITT_W_MK;
    ABC_WITT_W_SLOT_IN_CARRIER; RING_0]);;

let ABC_DECODER_NORMAL_FORM_LO_ADD_HI = prove
 (`!p s (r:A ring) n x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r)
        ==> ring_add (abc_witt_w p s r) (abc_decoder_normal_form_lo r s n x)
                     (abc_decoder_normal_form_hi r s n x) = x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_W_EXT THEN
  ASM_SMT_TAC[RING_ADD; ABC_DECODER_NORMAL_FORM_LO_IN;
    ABC_DECODER_NORMAL_FORM_HI_IN; ABC_WITT_W_SLOT_ADD_OF_DISJOINT;
    ABC_DECODER_NORMAL_FORM_SLOT_LO; ABC_DECODER_NORMAL_FORM_SLOT_HI;
    RING_ADD_LZERO; RING_ADD_RZERO; ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_DECODER_NORMAL_FORM_LO_HI_ADD = prove
 (`!p s (r:A ring) n x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s r) /\
        y IN ring_carrier(abc_witt_w p s r) /\
        (!j. j < s /\ n <= j ==> x j = ring_0 r) /\
        abc_witt_w_starts r n y
        ==> abc_decoder_normal_form_lo r s n (ring_add (abc_witt_w p s r) x y)
            = x /\
            abc_decoder_normal_form_hi r s n (ring_add (abc_witt_w p s r) x y)
                = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j < s
        ==> ring_add (abc_witt_w p s (r:A ring)) x y j =
            ring_add r ((x:num->A) j) ((y:num->A) j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_ADD_OF_DISJOINT THEN
    ASM_SMT_TAC[abc_witt_w_starts];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC ABC_WITT_W_EXT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`; `r:A ring`] THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_LO_IN; ABC_DECODER_NORMAL_FORM_HI_IN;
      RING_ADD] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_SLOT_LO;
               ABC_DECODER_NORMAL_FORM_SLOT_HI] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_witt_w_starts]) THEN
  COND_CASES_TAC THEN
  ASM_SMT_TAC[RING_ADD_LZERO; RING_ADD_RZERO; ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_DECODER_NORMAL_FORM_LO_ADD_EQ = prove
 (`!p s (r:A ring) n x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s r) /\
        y IN ring_carrier(abc_witt_w p s r) /\
        (!j. j < s /\ n <= j ==> x j = ring_0 r) /\
        abc_witt_w_starts r n y
        ==> abc_decoder_normal_form_lo r s n
              (ring_add (abc_witt_w p s r) x y) = x`,
  SMT_TAC[ABC_DECODER_NORMAL_FORM_LO_HI_ADD]);;

let ABC_DECODER_NORMAL_FORM_HI_ADD_EQ = prove
 (`!p s (r:A ring) n x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s r) /\
        y IN ring_carrier(abc_witt_w p s r) /\
        (!j. j < s /\ n <= j ==> x j = ring_0 r) /\
        abc_witt_w_starts r n y
        ==> abc_decoder_normal_form_hi r s n
              (ring_add (abc_witt_w p s r) x y) = y`,
  SMT_TAC[ABC_DECODER_NORMAL_FORM_LO_HI_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Factorization: the recursion splice, the factors N and tail.              *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_normal_form_splice_iter =
  new_recursive_definition num_RECURSION
 `(!p s (r:A ring) (g:num->num->num->A).
     abc_decoder_normal_form_splice_iter p s r g 0 =
     \rt:num#num. abc_decoder_entry g rt) /\
  (!p s (r:A ring) (g:num->num->num->A) n.
     abc_decoder_normal_form_splice_iter p s r g (SUC n) =
     \rt. ring_sub (abc_witt_w p s r) (abc_decoder_entry g rt)
            (ring_sum (abc_witt_w p s r) (abc_decoder_root_mid rt)
               (\k. ring_mul (abc_witt_w p s r)
                      (abc_decoder_normal_form_lo r s
                         (abc_decoder_root_step (abc_decoder_root_left rt k))
                         (abc_decoder_normal_form_splice_iter p s r g n
                            (abc_decoder_root_left rt k)))
                      (abc_decoder_normal_form_hi r s
                         (abc_decoder_root_step (abc_decoder_root_right rt k))
                         (abc_decoder_normal_form_splice_iter p s r g n
                            (abc_decoder_root_right rt k))))))`;;

let abc_decoder_normal_form_splice = new_definition
 `abc_decoder_normal_form_splice p s (r:A ring) (g:num->num->num->A)
                                 (rt:num#num) =
        abc_decoder_normal_form_splice_iter p s r g
          (abc_decoder_root_step rt) rt`;;

let ABC_DECODER_NORMAL_FORM_SPLICE_ITER_STABLE = prove
 (`!p s (r:A ring) g n rt m.
        rt IN abc_decoder_root s /\ abc_decoder_root_step rt <= n /\
        abc_decoder_root_step rt <= m
        ==> abc_decoder_normal_form_splice_iter p s r g m rt =
            abc_decoder_normal_form_splice_iter p s r g
              (abc_decoder_root_step rt) rt`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [MESON_TAC[ABC_DECODER_ROOT_STEP_POS; LE; LT_REFL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < abc_decoder_root_step rt` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_DECODER_ROOT_STEP_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `?m'. m = SUC m'` (X_CHOOSE_THEN `m':num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `m - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?d. abc_decoder_root_step rt = SUC d`
   (X_CHOOSE_THEN `d:num` (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th))
  THENL [EXISTS_TAC `abc_decoder_root_step rt - 1` THEN ASM_ARITH_TAC;
         ALL_TAC] THEN
  REWRITE_TAC[abc_decoder_normal_form_splice_iter] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[RING_SUM_EQ; ABC_DECODER_ROOT_LEFT_IN;
    ABC_DECODER_ROOT_RIGHT_IN; ABC_DECODER_ROOT_STEP_LEFT_LT;
    ABC_DECODER_ROOT_STEP_RIGHT_LT]);;

let ABC_DECODER_NORMAL_FORM_SPLICE_EQ = prove
 (`!p s (r:A ring) g rt.
        rt IN abc_decoder_root s
        ==> abc_decoder_normal_form_splice p s r g rt =
            ring_sub (abc_witt_w p s r) (abc_decoder_entry g rt)
              (ring_sum (abc_witt_w p s r) (abc_decoder_root_mid rt)
                 (\k. ring_mul (abc_witt_w p s r)
                        (abc_decoder_normal_form_lo r s
                           (abc_decoder_root_step (abc_decoder_root_left rt k))
                           (abc_decoder_normal_form_splice p s r g
                              (abc_decoder_root_left rt k)))
                        (abc_decoder_normal_form_hi r s
                           (abc_decoder_root_step (abc_decoder_root_right rt k))
                           (abc_decoder_normal_form_splice p s r g
                              (abc_decoder_root_right rt k)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_decoder_normal_form_splice] THEN
  SUBGOAL_THEN `0 < abc_decoder_root_step rt` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_DECODER_ROOT_STEP_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `?d. abc_decoder_root_step rt = SUC d`
   (X_CHOOSE_THEN `d:num` (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th))
  THENL [EXISTS_TAC `abc_decoder_root_step rt - 1` THEN ASM_ARITH_TAC;
         ALL_TAC] THEN
  REWRITE_TAC[abc_decoder_normal_form_splice_iter] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `abc_decoder_root_left rt k IN abc_decoder_root s /\
    abc_decoder_root_right rt k IN abc_decoder_root s /\
    abc_decoder_root_step (abc_decoder_root_left rt k) <= d /\
    abc_decoder_root_step (abc_decoder_root_right rt k) <= d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_ROOT_LEFT_IN; ABC_DECODER_ROOT_RIGHT_IN;
     ABC_DECODER_ROOT_STEP_LEFT_LT; ABC_DECODER_ROOT_STEP_RIGHT_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_SPLICE_ITER_STABLE]);;

let ABC_DECODER_NORMAL_FORM_SPLICE_IN = prove
 (`!p s (r:A ring) g rt.
        prime p /\ ~(p = 2) /\
        g IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        rt IN abc_decoder_root s
        ==> abc_decoder_normal_form_splice p s r g rt IN
            ring_carrier(abc_witt_w p s r)`,
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_SPLICE_EQ; RING_SUB; RING_SUM;
    ABC_DECODER_NORMAL_FORM_ENTRY_W]);;

let abc_decoder_normal_form_n = new_definition
 `abc_decoder_normal_form_n p s (r:A ring) (g:num->num->num->A) =
        abc_decoder_g_of_entry (abc_witt_w p s r) s
          (\rt. abc_decoder_normal_form_lo r s (abc_decoder_root_step rt)
                  (abc_decoder_normal_form_splice p s r g rt))`;;

let abc_decoder_normal_form_tail = new_definition
 `abc_decoder_normal_form_tail p s (r:A ring) (g:num->num->num->A) =
        abc_decoder_g_of_entry (abc_witt_w p s r) s
          (\rt. abc_decoder_normal_form_hi r s (abc_decoder_root_step rt)
                  (abc_decoder_normal_form_splice p s r g rt))`;;

let ABC_DECODER_NORMAL_FORM_ENTRY_N = prove
 (`!p s (r:A ring) g rt.
        rt IN abc_decoder_root s
        ==> abc_decoder_entry (abc_decoder_normal_form_n p s r g) rt =
            abc_decoder_normal_form_lo r s (abc_decoder_root_step rt)
              (abc_decoder_normal_form_splice p s r g rt)`,
  SIMP_TAC[abc_decoder_normal_form_n; ABC_DECODER_ENTRY_OF_ENTRY]);;

let ABC_DECODER_NORMAL_FORM_ENTRY_TAIL = prove
 (`!p s (r:A ring) g rt.
        rt IN abc_decoder_root s
        ==> abc_decoder_entry (abc_decoder_normal_form_tail p s r g) rt =
            abc_decoder_normal_form_hi r s (abc_decoder_root_step rt)
              (abc_decoder_normal_form_splice p s r g rt)`,
  SIMP_TAC[abc_decoder_normal_form_tail; ABC_DECODER_ENTRY_OF_ENTRY]);;

let ABC_DECODER_NORMAL_FORM_N_IN = prove
 (`!p s (r:A ring) g.
        prime p /\ ~(p = 2) /\
        g IN group_carrier(abc_decoder_g s (abc_witt_w p s r))
        ==> abc_decoder_normal_form_n p s r g IN
            group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
            abc_decoder_normal_form_tail p s r g IN
            group_carrier(abc_decoder_g s (abc_witt_w p s r))`,
  ASM_SMT_TAC[abc_decoder_normal_form_n; abc_decoder_normal_form_tail;
    ABC_DECODER_G_OF_ENTRY_IN; ABC_DECODER_NORMAL_FORM_LO_IN;
    ABC_DECODER_NORMAL_FORM_HI_IN; ABC_DECODER_NORMAL_FORM_SPLICE_IN]);;

let ABC_DECODER_NORMAL_FORM_IS_L_N = prove
 (`!p s (r:A ring) g.
        abc_decoder_normal_form_is_l r s (abc_decoder_normal_form_n p s r g)`,
  REWRITE_TAC[abc_decoder_normal_form_is_l] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_ENTRY_N; ABC_DECODER_NORMAL_FORM_SLOT_LO;
    GSYM NOT_LE]);;

let ABC_DECODER_NORMAL_FORM_IS_H_TAIL = prove
 (`!p s (r:A ring) g.
        abc_decoder_normal_form_is_h r s
          (abc_decoder_normal_form_tail p s r g)`,
  ASM_SMT_TAC[abc_decoder_normal_form_is_h; ABC_DECODER_NORMAL_FORM_ENTRY_TAIL;
    abc_witt_w_starts; abc_decoder_normal_form_hi; abc_witt_w_mk]);;

let ABC_DECODER_NORMAL_FORM_FACTOR = prove
 (`!p s (r:A ring) g.
        prime p /\ ~(p = 2) /\
        g IN group_carrier(abc_decoder_g s (abc_witt_w p s r))
        ==> group_mul(abc_decoder_g s (abc_witt_w p s r))
              (abc_decoder_normal_form_n p s r g)
              (abc_decoder_normal_form_tail p s r g) = g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ENTRY_EXT THEN
  MAP_EVERY EXISTS_TAC [`abc_witt_w p s (r:A ring)`; `s:num`] THEN
  ASM_SIMP_TAC[GROUP_MUL; ABC_DECODER_NORMAL_FORM_N_IN] THEN
  X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_MUL; ABC_DECODER_NORMAL_FORM_N_IN;
      ABC_DECODER_NORMAL_FORM_ENTRY_N; ABC_DECODER_NORMAL_FORM_ENTRY_TAIL;
               ABC_DECODER_NORMAL_FORM_LO_ADD_HI;
                   ABC_DECODER_NORMAL_FORM_SPLICE_IN] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
   [MATCH_MP ABC_DECODER_NORMAL_FORM_SPLICE_EQ (ASSUME `rt IN abc_decoder_root
       s`)] THEN
  MATCH_MP_TAC(MESON[]
   `!(r:A ring) e t t'.
        t' = t /\ ring_add r (ring_sub r e t) t = e
        ==> ring_add r (ring_sub r e t) t' = e`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; ABC_DECODER_NORMAL_FORM_ENTRY_N;
     ABC_DECODER_NORMAL_FORM_ENTRY_TAIL; ABC_DECODER_ROOT_LEFT_IN;
     ABC_DECODER_ROOT_RIGHT_IN];
    MATCH_MP_TAC(RING_RULE
     `!r e t:A. e IN ring_carrier r /\ t IN ring_carrier r
                ==> ring_add r (ring_sub r e t) t = e`) THEN
    ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_ENTRY_W; RING_SUM]]);;

let ABC_DECODER_NORMAL_FORM_IS_H_ONE = prove
 (`!p s (r:A ring).
        prime p /\ ~(p = 2)
        ==> abc_decoder_normal_form_is_h r s
              (group_id(abc_decoder_g s (abc_witt_w p s r)))`,
  SIMP_TAC[abc_decoder_normal_form_is_h; ABC_DECODER_ENTRY_ONE;
           ABC_WITT_W_STARTS_ZERO]);;

let ABC_DECODER_NORMAL_FORM_SPLICE_MUL = prove
 (`!p s (r:A ring) l h.
        prime p /\ ~(p = 2) /\
        l IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        h IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        abc_decoder_normal_form_is_l r s l /\
        abc_decoder_normal_form_is_h r s h
        ==> !rt. rt IN abc_decoder_root s
                 ==> abc_decoder_normal_form_splice p s r
                       (group_mul(abc_decoder_g s (abc_witt_w p s r)) l h) rt =
                     ring_add (abc_witt_w p s r) (abc_decoder_entry l rt)
                       (abc_decoder_entry h rt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n rt. rt IN abc_decoder_root s /\ abc_decoder_root_step rt <= n
           ==> abc_decoder_normal_form_splice p s r
                 (group_mul(abc_decoder_g s (abc_witt_w p s (r:A ring))) l h)
                 rt =
               ring_add (abc_witt_w p s r) (abc_decoder_entry l rt)
                 (abc_decoder_entry h rt)`
   (fun th -> MESON_TAC[th; LE_REFL]) THEN
  INDUCT_TAC THENL
   [MESON_TAC[ABC_DECODER_ROOT_STEP_POS; LE; LT_REFL]; ALL_TAC] THEN
  X_GEN_TAC `rt:num#num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_SPLICE_EQ; ABC_DECODER_ENTRY_MUL] THEN
  MATCH_MP_TAC(MESON[]
   `!(r:A ring) a b c c'.
        c' = c /\
        ring_sub r (ring_add r (ring_add r a b) c) c = ring_add r a b
        ==> ring_sub r (ring_add r (ring_add r a b) c) c' = ring_add r a b`)
  THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; ABC_DECODER_ROOT_LEFT_IN;
     ABC_DECODER_ROOT_RIGHT_IN; ABC_DECODER_ROOT_STEP_LEFT_LT;
     ABC_DECODER_ROOT_STEP_RIGHT_LT; ABC_DECODER_NORMAL_FORM_LO_ADD_EQ;
     ABC_DECODER_NORMAL_FORM_HI_ADD_EQ; ABC_DECODER_NORMAL_FORM_ENTRY_W;
     abc_decoder_normal_form_is_l; abc_decoder_normal_form_is_h];
    MATCH_MP_TAC(RING_RULE
     `!r a b c:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r
                  ==> ring_sub r (ring_add r (ring_add r a b) c) c =
                      ring_add r a b`) THEN
    ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_ENTRY_W; RING_SUM]]);;

let ABC_DECODER_NORMAL_FORM_N_UNIQUE = prove
 (`!p s (r:A ring) l h.
        prime p /\ ~(p = 2) /\
        l IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        h IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        abc_decoder_normal_form_is_l r s l /\
        abc_decoder_normal_form_is_h r s h
        ==> abc_decoder_normal_form_n p s r
              (group_mul(abc_decoder_g s (abc_witt_w p s r)) l h) = l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ENTRY_EXT THEN
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_N_IN; GROUP_MUL;
    ABC_DECODER_NORMAL_FORM_ENTRY_N; ABC_DECODER_NORMAL_FORM_SPLICE_MUL;
    ABC_DECODER_NORMAL_FORM_LO_ADD_EQ; ABC_DECODER_NORMAL_FORM_ENTRY_W;
    abc_decoder_normal_form_is_l; abc_decoder_normal_form_is_h]);;

let ABC_DECODER_NORMAL_FORM_IS_L_MAP = prove
 (`!s (r:A ring) (r':B ring) f l.
        ring_homomorphism(r,r') f /\
        abc_decoder_normal_form_is_l r s l
        ==> abc_decoder_normal_form_is_l r' s
              (oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1) l)`,
  REWRITE_TAC[abc_decoder_normal_form_is_l] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_MAP; o_THM] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let ABC_DECODER_NORMAL_FORM_IS_H_MAP = prove
 (`!s (r:A ring) (r':B ring) f h.
        ring_homomorphism(r,r') f /\
        abc_decoder_normal_form_is_h r s h
        ==> abc_decoder_normal_form_is_h r' s
              (oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1) h)`,
  REWRITE_TAC[abc_decoder_normal_form_is_h; abc_witt_w_starts] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_MAP; o_THM] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let ABC_DECODER_NORMAL_FORM_MAP_HOM = prove
 (`!p s (r:A ring) (r':B ring) f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,r') f
        ==> group_homomorphism
              (abc_decoder_g s (abc_witt_w p s r),
               abc_decoder_g s (abc_witt_w p s r'))
              (oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1))`,
  ASM_SIMP_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP;
    ABC_WITT_W_MAP]);;

let ABC_DECODER_NORMAL_FORM_MAP_N = prove
 (`!p s (r:A ring) (r':B ring) f g.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,r') f /\
        g IN group_carrier(abc_decoder_g s (abc_witt_w p s r))
        ==> oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1)
              (abc_decoder_normal_form_n p s r g) =
            abc_decoder_normal_form_n p s r'
              (oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1) g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_DECODER_NORMAL_FORM_MAP_HOM) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [GSYM(MATCH_MP
      ABC_DECODER_NORMAL_FORM_FACTOR
    (CONJ (ASSUME `prime p`) (CONJ (ASSUME `~(p = 2)`)
       (ASSUME `g IN group_carrier(abc_decoder_g s (abc_witt_w p s (r:A
           ring)))`))))] THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_N_IN] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_DECODER_NORMAL_FORM_N_UNIQUE THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_N_IN] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_IS_L_MAP;
     ABC_DECODER_NORMAL_FORM_IS_L_N];
    ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_IS_H_MAP;
      ABC_DECODER_NORMAL_FORM_IS_H_TAIL]]);;

let ABC_DECODER_NORMAL_FORM_IS_L_N_EQ_SELF = prove
 (`!p s (r:A ring) l.
        prime p /\ ~(p = 2) /\
        l IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        abc_decoder_normal_form_is_l r s l
        ==> abc_decoder_normal_form_n p s r l = l`,
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_N_UNIQUE; GROUP_ID;
    ABC_DECODER_NORMAL_FORM_IS_H_ONE; GROUP_MUL_RID]);;

let ABC_DECODER_NORMAL_FORM_N_MUL_RIGHT = prove
 (`!p s (r:A ring) g h.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        g IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        h IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        abc_decoder_normal_form_is_h r s h
        ==> abc_decoder_normal_form_n p s r
              (group_mul(abc_decoder_g s (abc_witt_w p s r)) g h) =
            abc_decoder_normal_form_n p s r g`,
  ASM_SMT_TAC[GROUP_MUL_ASSOC; ABC_DECODER_NORMAL_FORM_N_IN;
    ABC_DECODER_NORMAL_FORM_FACTOR; ABC_DECODER_NORMAL_FORM_N_UNIQUE; GROUP_MUL;
    ABC_DECODER_NORMAL_FORM_IS_L_N; ABC_DECODER_NORMAL_FORM_IS_H_MUL;
    ABC_DECODER_NORMAL_FORM_IS_H_TAIL]);;

let ABC_DECODER_NORMAL_FORM_N_MUL_N = prove
 (`!p s (r:A ring) g g'.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        g IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        g' IN group_carrier(abc_decoder_g s (abc_witt_w p s r))
        ==> abc_decoder_normal_form_n p s r
              (group_mul(abc_decoder_g s (abc_witt_w p s r)) g
                 (abc_decoder_normal_form_n p s r g')) =
            abc_decoder_normal_form_n p s r
              (group_mul(abc_decoder_g s (abc_witt_w p s r)) g g')`,
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_N_MUL_RIGHT; GROUP_MUL;
    ABC_DECODER_NORMAL_FORM_N_IN; ABC_DECODER_NORMAL_FORM_IS_H_TAIL;
    GROUP_MUL_ASSOC; ABC_DECODER_NORMAL_FORM_FACTOR]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates on the exposed locus.                                         *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_normal_form_coords = new_definition
 `abc_decoder_normal_form_coords (g:num->num->num->A) (v:(num#num)#num) =
        abc_decoder_entry g (FST v) (SND v)`;;

let abc_decoder_normal_form_cell = new_definition
 `abc_decoder_normal_form_cell p s (r:A ring) (x:(num#num)#num->A) =
        abc_decoder_g_of_entry (abc_witt_w p s r) s
          (\rt. abc_witt_w_mk r s
                  (\j. if j < abc_decoder_root_step rt then x (rt,j)
                       else ring_0 r))`;;

let ABC_DECODER_NORMAL_FORM_CELL_IN = prove
 (`!p s (r:A ring) x.
        prime p /\ ~(p = 2) /\
        (!v. v IN abc_decoder_slot s ==> x v IN ring_carrier r)
        ==> abc_decoder_normal_form_cell p s r x IN
            group_carrier(abc_decoder_g s (abc_witt_w p s r))`,
  ASM_SMT_TAC[abc_decoder_normal_form_cell; ABC_DECODER_G_OF_ENTRY_IN;
    ABC_WITT_W_MK; RING_0; IN_ABC_DECODER_SLOT]);;

let ABC_DECODER_NORMAL_FORM_SLOT_CELL = prove
 (`!p s (r:A ring) x rt j.
        rt IN abc_decoder_root s /\ j < s
        ==> abc_decoder_entry (abc_decoder_normal_form_cell p s r x) rt j =
            if j < abc_decoder_root_step rt then x (rt,j) else ring_0 r`,
  SIMP_TAC[abc_decoder_normal_form_cell; ABC_DECODER_ENTRY_OF_ENTRY;
           ABC_WITT_W_SLOT_MK]);;

let ABC_DECODER_NORMAL_FORM_IS_L_CELL = prove
 (`!p s (r:A ring) x.
        abc_decoder_normal_form_is_l r s
          (abc_decoder_normal_form_cell p s r x)`,
  REWRITE_TAC[abc_decoder_normal_form_is_l] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_SLOT_CELL; GSYM NOT_LE]);;

let ABC_DECODER_NORMAL_FORM_COORDS_CELL = prove
 (`!p s (r:A ring) x v.
        v IN abc_decoder_slot s
        ==> abc_decoder_normal_form_coords
              (abc_decoder_normal_form_cell p s r x) v = x v`,
  ASM_SMT_TAC[IN_ABC_DECODER_SLOT; abc_decoder_normal_form_coords;
    ABC_DECODER_ROOT_STEP_LE; ABC_DECODER_NORMAL_FORM_SLOT_CELL]);;

let ABC_DECODER_NORMAL_FORM_IS_L_CELL_COORDS = prove
 (`!p s (r:A ring) l.
        prime p /\ ~(p = 2) /\
        l IN group_carrier(abc_decoder_g s (abc_witt_w p s r)) /\
        abc_decoder_normal_form_is_l r s l
        ==> abc_decoder_normal_form_cell p s r
              (abc_decoder_normal_form_coords l) = l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ENTRY_EXT THEN
  MAP_EVERY EXISTS_TAC [`abc_witt_w p s (r:A ring)`; `s:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_CELL_IN; IN_ABC_DECODER_SLOT;
      abc_decoder_normal_form_coords;
      ABC_WITT_W_SLOT_IN_CARRIER; ABC_DECODER_NORMAL_FORM_ENTRY_W];
    ALL_TAC] THEN
  X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_EXT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`; `r:A ring`] THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_ENTRY_W] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_ENTRY_W;
      ABC_DECODER_NORMAL_FORM_CELL_IN; IN_ABC_DECODER_SLOT;
      abc_decoder_normal_form_coords; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_SLOT_CELL; abc_decoder_normal_form_coords;
    abc_decoder_normal_form_is_l]);;

let ABC_DECODER_NORMAL_FORM_N_CELL = prove
 (`!p s (r:A ring) x.
        prime p /\ ~(p = 2) /\
        (!v. v IN abc_decoder_slot s ==> x v IN ring_carrier r)
        ==> abc_decoder_normal_form_n p s r
              (abc_decoder_normal_form_cell p s r x) =
            abc_decoder_normal_form_cell p s r x`,
  SIMP_TAC[ABC_DECODER_NORMAL_FORM_IS_L_N_EQ_SELF;
      ABC_DECODER_NORMAL_FORM_CELL_IN; ABC_DECODER_NORMAL_FORM_IS_L_CELL]);;

let ABC_DECODER_NORMAL_FORM_CELL_COORDS_N = prove
 (`!p s (r:A ring) g.
        prime p /\ ~(p = 2) /\
        g IN group_carrier(abc_decoder_g s (abc_witt_w p s r))
        ==> abc_decoder_normal_form_cell p s r
              (abc_decoder_normal_form_coords
                 (abc_decoder_normal_form_n p s r g)) =
            abc_decoder_normal_form_n p s r g`,
  SIMP_TAC[ABC_DECODER_NORMAL_FORM_IS_L_CELL_COORDS;
      ABC_DECODER_NORMAL_FORM_N_IN; ABC_DECODER_NORMAL_FORM_IS_L_N]);;

let ABC_DECODER_NORMAL_FORM_MAP_COORDS = prove
 (`!s (f:A->B) g v.
        v IN abc_decoder_slot s
        ==> f (abc_decoder_normal_form_coords g v) =
            abc_decoder_normal_form_coords
              (oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1) g) v`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(SYM(ISPEC `v:(num#num)#num` PAIR)) THEN
  REWRITE_TAC[IN_ABC_DECODER_SLOT; abc_decoder_normal_form_coords] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ABC_DECODER_ENTRY_MAP; o_THM]);;

let ABC_DECODER_NORMAL_FORM_MAP_CELL = prove
 (`!p s (r:A ring) (r':B ring) f x.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,r') f /\
        (!v. v IN abc_decoder_slot s ==> x v IN ring_carrier r)
        ==> oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1)
              (abc_decoder_normal_form_cell p s r x) =
            abc_decoder_normal_form_cell p s r' (\v. f (x v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_DECODER_NORMAL_FORM_MAP_HOM) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ABC_DECODER_ENTRY_EXT THEN
  MAP_EVERY EXISTS_TAC [`abc_witt_w p s (r':B ring)`; `s:num`] THEN
  SUBGOAL_THEN `!v. v IN abc_decoder_slot s ==> (f:A->B) (x v) IN ring_carrier
      r'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `oai_linear_algebra_unitriangular_map (\w. (f:A->B) o w) (s + 1)
      (abc_decoder_normal_form_cell p s (r:A ring) x) IN
    group_carrier (abc_decoder_g s (abc_witt_w p s (r':B ring)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_CELL_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_CELL_IN] THEN
  X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_EXT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`; `r':B ring`] THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_ENTRY_W;
      ABC_DECODER_NORMAL_FORM_CELL_IN] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_MAP; o_THM;
      ABC_DECODER_NORMAL_FORM_SLOT_CELL] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0]);;
