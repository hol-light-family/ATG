(* ========================================================================= *)
(* Polynomial translates of the normal-form cell: orbits exist               *)
(* (ABC_DECODER_ORBIT_STATEMENT), with point g v the slot coordinates of the *)
(* normal form N (g cell(X)) of the integral matrix g acting on the generic  *)
(* cell. Functoriality computes substitutions by specializing group          *)
(* operations; the weight estimates give the degree bound and the center;    *)
(* two one-parameter arguments (a dilation to the identity, and the          *)
(* elementary line anchored at an integer with the discrepancy moved into    *)
(* the increment by conjugation) give the unitriangularity and the line.     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_decoder_orbit.ml, ABC/abc_decoder_orbit_normal.ml, *)
(*   ABC/abc_decoder_orbit_weights.ml and ABC/abc_decoder_parameter.ml.      *)
(* - ABC_DECODER_ORBIT_STATEMENT gives a point with abc_decoder_orbit p s    *)
(*   point for every prime p other than 2 and s nonzero (the Witt ring of    *)
(*   ABC/abc_witt_vec.ml is a ring for odd p only).                          *)
(* - The lemmas of the proof have the prefix ABC_DECODER_ORBIT_PROOF_. The   *)
(*   conditions of an orbit are proved from _TRANS_SUBRING (the typing),     *)
(*   _TRANS_HAS_DEGREE (the degree bounds), _TRI, _CENTER and _LINE; _LINE   *)
(*   uses _CHANGE (the change of increment); _CENTER and _CHANGE use         *)
(*   _SUBST_TRANS (substitution into a translate).                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 53 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_decoder_orbit.ml";;
needs "ABC/abc_decoder_orbit_weights.ml";;
needs "ABC/abc_decoder_parameter.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Polynomial ring helpers, under the names of this file: the lemmas         *)
(* ABC_DECODER_TRANSFER_EXTEND_SUBRING of ABC/abc_decoder_packet_option.ml   *)
(* and ABC_DECODER_TRANSFER_W_MAP_INT of ABC/abc_decoder_orbit.ml are cited. *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PROOF_EXTEND_SUBRING = prove
 (`!(r:A ring) (S:V->bool) (tw:W->bool) x p.
        (!i. i IN S ==> x i IN ring_carrier(poly_ring r tw)) /\
        p IN ring_carrier(poly_ring r S)
        ==> poly_extend (r,poly_ring r (:W)) (poly_const r) x p IN
            ring_carrier(poly_ring r tw)`,
  MATCH_ACCEPT_TAC ABC_DECODER_TRANSFER_EXTEND_SUBRING);;

let ABC_DECODER_ORBIT_PROOF_POLY_1_IN = prove
 (`!(k:A ring) (s:V->bool). poly_1 k IN ring_carrier(poly_ring k s)`,
  ASM_SMT_TAC[RING_1; POLY_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Integral matrices viewed over the Witt ring, as the map of ring_of_int:   *)
(* entries, elementary and central matrices, change of the ring              *)
(* (ABC_DECODER_ORBIT_PROOF_ENTRY_LIFT, _LIFT_SIMPLE, _LIFT_CENTRAL,         *)
(* _MAP_LIFT).                                                               *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PROOF_MAP_MAP = prove
 (`!(f:B->C) (g:A->B) n x.
        oai_linear_algebra_unitriangular_map f n
          (oai_linear_algebra_unitriangular_map g n x) =
        oai_linear_algebra_unitriangular_map (f o g) n x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[oai_linear_algebra_unitriangular_map; rmatrix_map; FUN_EQ_THM]
      THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  ASM_CASES_TAC `i < (n:num)` THEN ASM_CASES_TAC `j < (n:num)` THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; o_THM]);;

let ABC_DECODER_ORBIT_PROOF_W_MAP_INT = prove
 (`!p s (r1:A ring) (r2:B ring) g k.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r1,r2) g
        ==> g o ring_of_int (abc_witt_w p s r1) k =
            ring_of_int (abc_witt_w p s r2) k`,
  MATCH_ACCEPT_TAC ABC_DECODER_TRANSFER_W_MAP_INT);;

let ABC_DECODER_ORBIT_PROOF_LIFT_HOM = prove
 (`!p s (R:A ring).
        group_homomorphism
          (abc_decoder_g s integer_ring, abc_decoder_g s (abc_witt_w p s R))
          (oai_linear_algebra_unitriangular_map
             (ring_of_int (abc_witt_w p s R)) (s + 1))`,
  ASM_SMT_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let ABC_DECODER_ORBIT_PROOF_LIFT_IN = prove
 (`!p s (R:A ring) g.
        g IN group_carrier(abc_decoder_g s integer_ring)
        ==> oai_linear_algebra_unitriangular_map
              (ring_of_int (abc_witt_w p s R)) (s + 1) g IN
            group_carrier(abc_decoder_g s (abc_witt_w p s R))`,
  MATCH_ACCEPT_TAC(MATCH_MP
   (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IN_CARRIER)
   (SPEC_ALL ABC_DECODER_ORBIT_PROOF_LIFT_HOM)));;

let ABC_DECODER_ORBIT_PROOF_LIFT_MUL = prove
 (`!p s (R:A ring) g h.
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        h IN group_carrier(abc_decoder_g s integer_ring)
        ==> oai_linear_algebra_unitriangular_map
              (ring_of_int (abc_witt_w p s R)) (s + 1)
              (group_mul(abc_decoder_g s integer_ring) g h) =
            group_mul(abc_decoder_g s (abc_witt_w p s R))
              (oai_linear_algebra_unitriangular_map
                 (ring_of_int (abc_witt_w p s R)) (s + 1) g)
              (oai_linear_algebra_unitriangular_map
                 (ring_of_int (abc_witt_w p s R)) (s + 1) h)`,
  SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL
    (SPEC_ALL ABC_DECODER_ORBIT_PROOF_LIFT_HOM)]);;

let ABC_DECODER_ORBIT_PROOF_MAP_LIFT = prove
 (`!p s (R1:A ring) (R2:B ring) f g.
        prime p /\ ~(p = 2) /\ ring_homomorphism(R1,R2) f
        ==> oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1)
              (oai_linear_algebra_unitriangular_map
                 (ring_of_int (abc_witt_w p s R1)) (s + 1) g) =
            oai_linear_algebra_unitriangular_map
              (ring_of_int (abc_witt_w p s R2)) (s + 1) g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_DECODER_ORBIT_PROOF_MAP_MAP] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; ABC_DECODER_ORBIT_PROOF_W_MAP_INT]);;

let ABC_DECODER_ORBIT_PROOF_ENTRY_LIFT = prove
 (`!p s (R:A ring) g rt.
        rt IN abc_decoder_root s
        ==> abc_decoder_entry
              (oai_linear_algebra_unitriangular_map
                 (ring_of_int (abc_witt_w p s R)) (s + 1) g) rt =
            ring_of_int (abc_witt_w p s R) (abc_decoder_entry g rt)`,
  SIMP_TAC[ABC_DECODER_ENTRY_MAP]);;

let ABC_DECODER_ORBIT_PROOF_LIFT_SIMPLE = prove
 (`!p s (R:A ring) i x.
        i < s
        ==> oai_linear_algebra_unitriangular_map
              (ring_of_int (abc_witt_w p s R)) (s + 1)
              (abc_decoder_simple integer_ring s i x) =
            abc_decoder_simple (abc_witt_w p s R) s i
              (ring_of_int (abc_witt_w p s R) x)`,
  ASM_SMT_TAC[ABC_DECODER_MAP_SIMPLE; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    INTEGER_RING]);;

let ABC_DECODER_ORBIT_PROOF_LIFT_CENTRAL = prove
 (`!p s (R:A ring) x.
        ~(s = 0)
        ==> oai_linear_algebra_unitriangular_map
              (ring_of_int (abc_witt_w p s R)) (s + 1)
              (abc_decoder_central integer_ring s x) =
            abc_decoder_central (abc_witt_w p s R) s
              (ring_of_int (abc_witt_w p s R) x)`,
  ASM_SMT_TAC[ABC_DECODER_MAP_CENTRAL; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    INTEGER_RING]);;

let ABC_DECODER_ORBIT_PROOF_OF_UPPER_EQ = prove
 (`!(r:A ring) n f g.
        (!i j. i < j /\ j < n ==> f i j = g i j)
        ==> oai_linear_algebra_unitriangular_of_upper r n f =
            oai_linear_algebra_unitriangular_of_upper r n g`,
  ASM_SMT_TAC[oai_linear_algebra_unitriangular_of_upper;
    RESTRICTION_EXTENSION]);;

let ABC_DECODER_ORBIT_PROOF_CELL_EQ = prove
 (`!p s (R:A ring) x y.
        (!v. v IN abc_decoder_slot s ==> x v = y v)
        ==> abc_decoder_normal_form_cell p s R x =
            abc_decoder_normal_form_cell p s R y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_decoder_normal_form_cell; abc_decoder_g_of_entry] THEN
  MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_OF_UPPER_EQ THEN
  ASM_SMT_TAC[abc_witt_w_mk; FUN_EQ_THM; IN_ABC_DECODER_SLOT;
    IN_ABC_DECODER_ROOT]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality of N on translates of the cell                              *)
(* (ABC_DECODER_ORBIT_PROOF_MAP_N_CELL); integral matrices have the degree   *)
(* bounds (ABC_DECODER_ORBIT_PROOF_HAS_DEGREE_LIFT).                         *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PROOF_MAP_PROD = prove
 (`!p s (R1:A ring) (R2:B ring) f x y.
        prime p /\ ~(p = 2) /\ ring_homomorphism(R1,R2) f /\
        x IN group_carrier(abc_decoder_g s (abc_witt_w p s R1)) /\
        y IN group_carrier(abc_decoder_g s (abc_witt_w p s R1))
        ==> oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1)
              (group_mul(abc_decoder_g s (abc_witt_w p s R1)) x y) =
            group_mul(abc_decoder_g s (abc_witt_w p s R2))
              (oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1) x)
              (oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1) y)`,
  MESON_TAC[ABC_DECODER_NORMAL_FORM_MAP_HOM; GROUP_HOMOMORPHISM_MUL]);;

let ABC_DECODER_ORBIT_PROOF_MAP_INV = prove
 (`!p s (R1:A ring) (R2:B ring) f x.
        prime p /\ ~(p = 2) /\ ring_homomorphism(R1,R2) f /\
        x IN group_carrier(abc_decoder_g s (abc_witt_w p s R1))
        ==> oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1)
              (group_inv(abc_decoder_g s (abc_witt_w p s R1)) x) =
            group_inv(abc_decoder_g s (abc_witt_w p s R2))
              (oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1) x)`,
  MESON_TAC[ABC_DECODER_NORMAL_FORM_MAP_HOM; GROUP_HOMOMORPHISM_INV]);;

let ABC_DECODER_ORBIT_PROOF_MAP_N_CELL = prove
 (`!p s (R1:A ring) (R2:B ring) f h x.
        prime p /\ ~(p = 2) /\ ring_homomorphism(R1,R2) f /\
        h IN group_carrier(abc_decoder_g s (abc_witt_w p s R1)) /\
        (!v. v IN abc_decoder_slot s ==> x v IN ring_carrier R1)
        ==> oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1)
              (abc_decoder_normal_form_n p s R1
                 (group_mul(abc_decoder_g s (abc_witt_w p s R1)) h
                    (abc_decoder_normal_form_cell p s R1 x))) =
            abc_decoder_normal_form_n p s R2
              (group_mul(abc_decoder_g s (abc_witt_w p s R2))
                 (oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1) h)
                 (abc_decoder_normal_form_cell p s R2 (\v. f (x v))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_decoder_normal_form_cell p s R1 (x:(num#num)#num->A) IN
    group_carrier(abc_decoder_g s (abc_witt_w p s R1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_CELL_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC(map (ISPECL [`p:num`; `s:num`; `R1:A ring`; `R2:B ring`])
    [ABC_DECODER_NORMAL_FORM_MAP_N; ABC_DECODER_ORBIT_PROOF_MAP_PROD;
     ABC_DECODER_NORMAL_FORM_MAP_CELL] @ [GROUP_MUL]));;

let ABC_DECODER_ORBIT_PROOF_DEG_INT = prove
 (`!p s (r:A ring) (w:X->real) d k.
        prime p /\ ~(p = 2) /\ &0 <= d
        ==> abc_witt_w_deg p s r w d
              (ring_of_int (abc_witt_w p s (poly_ring r (:X))) k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:X)`;
    `poly_const (r:A ring):A->(X->num)->A`; `k:int`]
    ABC_DECODER_ORBIT_PROOF_W_MAP_INT) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[ABC_WITT_W_DEG_MONO; ABC_WITT_W_DEG_MAP_C]);;

let ABC_DECODER_ORBIT_PROOF_HAS_DEGREE_LIFT = prove
 (`!p s (r:A ring) (w:X->real) g.
        prime p /\ ~(p = 2)
        ==> abc_decoder_normal_form_has_degree p s r w
              (oai_linear_algebra_unitriangular_map
                 (ring_of_int (abc_witt_w p s (poly_ring r (:X)))) (s + 1) g)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_decoder_normal_form_has_degree;
    ABC_DECODER_ORBIT_PROOF_ENTRY_LIFT; ABC_DECODER_ORBIT_PROOF_DEG_INT;
    REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* Restriction to a set of variables. If the substitution that kills the     *)
(* other variables fixes a matrix, the normal-form coordinates lie in the    *)
(* smaller polynomial ring. Membership and degree of the translates.         *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PROOF_POLY_0_IN = prove
 (`!(r:A ring) (S:V->bool). poly_0 r IN ring_carrier(poly_ring r S)`,
  MESON_TAC[RING_0; POLY_RING_CLAUSES]);;

let ABC_DECODER_ORBIT_PROOF_RHO_HOM = prove
 (`!(r:A ring) (tt:X->bool).
        ring_homomorphism(poly_ring r (:X),poly_ring r (:X))
          (poly_extend (r,poly_ring r (:X)) (poly_const r)
             (\v. if v IN tt then poly_var r v else poly_0 r))`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST;
    POLY_VAR_UNIV; ABC_DECODER_ORBIT_PROOF_POLY_0_IN]);;

let ABC_DECODER_ORBIT_PROOF_RHO_IN = prove
 (`!(r:A ring) (tt:X->bool) f.
        f IN ring_carrier(poly_ring r (:X))
        ==> poly_extend (r,poly_ring r (:X)) (poly_const r)
              (\v. if v IN tt then poly_var r v else poly_0 r) f IN
            ring_carrier(poly_ring r tt)`,
  ASM_SMT_TAC[ABC_DECODER_ORBIT_PROOF_EXTEND_SUBRING; POLY_VAR;
    ABC_DECODER_ORBIT_PROOF_POLY_0_IN]);;

let ABC_DECODER_ORBIT_PROOF_RHO_FIX = prove
 (`!(r:A ring) (tt:X->bool) f.
        f IN ring_carrier(poly_ring r tt)
        ==> poly_extend (r,poly_ring r (:X)) (poly_const r)
              (\v. if v IN tt then poly_var r v else poly_0 r) f = f`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `poly_extend (r,poly_ring r (:X)) (poly_const r) (poly_var r)
       (f:(X->num)->A)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_EXTEND_EQ; POLY_VAR_UNIV];
    ASM_SIMP_TAC[POLY_EXTEND_ID; POLY_RING_MONO; SUBSET_UNIV]]);;

let ABC_DECODER_ORBIT_PROOF_RHO_TEICH = prove
 (`!(r:A ring) (tt:X->bool) s a.
        a IN ring_carrier(poly_ring r tt)
        ==> poly_extend (r,poly_ring r (:X)) (poly_const r)
              (\v. if v IN tt then poly_var r v else poly_0 r) o
            abc_witt_w_teich (poly_ring r (:X)) s a =
            abc_witt_w_teich (poly_ring r (:X)) s a`,
  SIMP_TAC[MATCH_MP ABC_WITT_W_MAP_TEICH
             (SPEC_ALL ABC_DECODER_ORBIT_PROOF_RHO_HOM);
           ABC_DECODER_ORBIT_PROOF_RHO_FIX]);;

let ABC_DECODER_ORBIT_PROOF_RHO_CELL = prove
 (`!p s (r:A ring) (tt:X->bool) x.
        prime p /\ ~(p = 2) /\
        (!v. v IN abc_decoder_slot s ==> x v IN ring_carrier(poly_ring r tt))
        ==> oai_linear_algebra_unitriangular_map
              (\w. poly_extend (r,poly_ring r (:X)) (poly_const r)
                     (\v. if v IN tt then poly_var r v else poly_0 r) o w)
              (s + 1) (abc_decoder_normal_form_cell p s (poly_ring r (:X)) x) =
            abc_decoder_normal_form_cell p s (poly_ring r (:X)) x`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:X)`;
              `poly_ring (r:A ring) (:X)`] ABC_DECODER_NORMAL_FORM_MAP_CELL) o
    lhand o snd) THEN
  ASM_REWRITE_TAC[ABC_DECODER_ORBIT_PROOF_RHO_HOM] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[POLY_RING_MONO; SUBSET_UNIV]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_CELL_EQ THEN
  ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_RHO_FIX]);;

let ABC_DECODER_ORBIT_PROOF_COORDS_IN = prove
 (`!p s (R:A ring) M v.
        prime p /\ ~(p = 2) /\
        M IN group_carrier(abc_decoder_g s (abc_witt_w p s R)) /\
        v IN abc_decoder_slot s
        ==> abc_decoder_normal_form_coords M v IN ring_carrier R`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_decoder_normal_form_coords] THEN
  MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABC_DECODER_ENTRY_IN_CARRIER THEN
  EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(v:(num#num)#num) IN abc_decoder_slot s` THEN
  SIMP_TAC[abc_decoder_slot; IN_ELIM_THM]);;

let ABC_DECODER_ORBIT_PROOF_COORDS_SUBRING2 = prove
 (`!p s (r:A ring) (tt:X->bool) M v.
        prime p /\ ~(p = 2) /\
        M IN group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring r
            (:X)))) /\
        oai_linear_algebra_unitriangular_map
          (\w. poly_extend (r,poly_ring r (:X)) (poly_const r)
                 (\v. if v IN tt then poly_var r v else poly_0 r) o w) (s + 1)
                     M = M /\
        v IN abc_decoder_slot s
        ==> abc_decoder_normal_form_coords
              (abc_decoder_normal_form_n p s (poly_ring r (:X)) M) v IN
            ring_carrier(poly_ring r tt)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:X)`;
    `poly_ring (r:A ring) (:X)`;
    `poly_extend (r,poly_ring r (:X)) (poly_const r)
       (\v. if v IN tt then poly_var r v else poly_0 (r:A ring))`;
    `M:num->num->num->(X->num)->A`] ABC_DECODER_NORMAL_FORM_MAP_N) THEN
  ASM_REWRITE_TAC[ABC_DECODER_ORBIT_PROOF_RHO_HOM] THEN
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_MAP_COORDS;
    ABC_DECODER_ORBIT_PROOF_RHO_IN; ABC_DECODER_ORBIT_PROOF_COORDS_IN;
    ABC_DECODER_NORMAL_FORM_N_IN]);;

let ABC_DECODER_ORBIT_PROOF_COORDS_SUBRING = prove
 (`!p s (r:A ring) (tt:X->bool) h x v.
        prime p /\ ~(p = 2) /\
        h IN group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring r
            (:X)))) /\
        oai_linear_algebra_unitriangular_map
          (\w. poly_extend (r,poly_ring r (:X)) (poly_const r)
                 (\v. if v IN tt then poly_var r v else poly_0 r) o w) (s + 1)
                     h = h /\
        (!v. v IN abc_decoder_slot s ==> x v IN ring_carrier(poly_ring r tt)) /\
        v IN abc_decoder_slot s
        ==> abc_decoder_normal_form_coords
              (abc_decoder_normal_form_n p s (poly_ring r (:X))
                 (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r
                     (:X)))) h
                    (abc_decoder_normal_form_cell p s (poly_ring r (:X)) x)))
                        v IN
            ring_carrier(poly_ring r tt)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_decoder_normal_form_cell p s (poly_ring r (:X))
      (x:(num#num)#num->(X->num)->A) IN
    group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_NORMAL_FORM_CELL_IN THEN
    ASM_MESON_TAC[POLY_RING_MONO; SUBSET_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_COORDS_SUBRING2 THEN
  ASM_SIMP_TAC[GROUP_MUL; ABC_DECODER_ORBIT_PROOF_RHO_HOM;
    ABC_DECODER_ORBIT_PROOF_RHO_CELL;
    ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:X)`;
            `poly_ring (r:A ring) (:X)`] ABC_DECODER_ORBIT_PROOF_MAP_PROD]);;

let ABC_DECODER_ORBIT_PROOF_TRANS_IN = prove
 (`!p s (r:A ring) (x:(num#num)#num->(X->num)->A) g.
        prime p /\ ~(p = 2) /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        (!v. v IN abc_decoder_slot s ==> x v IN ring_carrier(poly_ring r (:X)))
        ==> abc_decoder_normal_form_n p s (poly_ring r (:X))
              (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
                 (oai_linear_algebra_unitriangular_map
                    (ring_of_int (abc_witt_w p s (poly_ring r (:X)))) (s + 1) g)
                 (abc_decoder_normal_form_cell p s (poly_ring r (:X)) x)) IN
            group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))`,
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_N_IN; GROUP_MUL;
    ABC_DECODER_ORBIT_PROOF_LIFT_IN; ABC_DECODER_NORMAL_FORM_CELL_IN]);;

let ABC_DECODER_ORBIT_PROOF_TRANS_HAS_DEGREE = prove
 (`!p s (r:A ring) (w:X->real) (x:(num#num)#num->(X->num)->A) g.
        prime p /\ ~(p = 2) /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        (!v. v IN abc_decoder_slot s ==> x v IN ring_carrier(poly_ring r
            (:X))) /\
        (!v. v IN abc_decoder_slot s
             ==> abc_witt_deg r w (abc_decoder_carnot p v) (x v))
        ==> abc_decoder_normal_form_has_degree p s r w
              (abc_decoder_normal_form_n p s (poly_ring r (:X))
                 (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
                    (oai_linear_algebra_unitriangular_map
                       (ring_of_int (abc_witt_w p s (poly_ring r (:X)))) (s +
                           1) g)
                    (abc_decoder_normal_form_cell p s (poly_ring r (:X)) x)))`,
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_HAS_DEGREE_NORMAL; GROUP_MUL;
    ABC_DECODER_ORBIT_PROOF_LIFT_IN; ABC_DECODER_NORMAL_FORM_CELL_IN;
    ABC_DECODER_NORMAL_FORM_HAS_DEGREE_MUL;
    ABC_DECODER_ORBIT_PROOF_HAS_DEGREE_LIFT;
    ABC_DECODER_NORMAL_FORM_HAS_DEGREE_CELL]);;

let ABC_DECODER_ORBIT_PROOF_TRANS_SUBRING = prove
 (`!p s (r:A ring) (tt:X->bool) (x:(num#num)#num->(X->num)->A) g v.
        prime p /\ ~(p = 2) /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        (!v. v IN abc_decoder_slot s ==> x v IN ring_carrier(poly_ring r tt)) /\
        v IN abc_decoder_slot s
        ==> abc_decoder_normal_form_coords
              (abc_decoder_normal_form_n p s (poly_ring r (:X))
                 (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
                    (oai_linear_algebra_unitriangular_map
                       (ring_of_int (abc_witt_w p s (poly_ring r (:X)))) (s +
                           1) g)
                    (abc_decoder_normal_form_cell p s (poly_ring r (:X)) x)))
                        v IN
            ring_carrier(poly_ring r tt)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_COORDS_SUBRING THEN
  ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_LIFT_IN] THEN MATCH_MP_TAC
      ABC_DECODER_ORBIT_PROOF_MAP_LIFT THEN
  ASM_REWRITE_TAC[ABC_DECODER_ORBIT_PROOF_RHO_HOM]);;

(* ------------------------------------------------------------------------- *)
(* Unitriangularity: dilation of the translating element from zero to one.   *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PROOF_SCALE_IN = prove
 (`!(R:A ring) s c x.
        c IN ring_carrier R /\ x IN group_carrier(abc_decoder_g s R)
        ==> oai_linear_algebra_unitriangular_scale R (s + 1) c x IN
            group_carrier(abc_decoder_g s R)`,
  REWRITE_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_CLOSED]);;

let ABC_DECODER_ORBIT_PROOF_SCALE_ZERO_ONE = prove
 (`!(R:A ring) s x.
        x IN group_carrier(abc_decoder_g s R)
        ==> oai_linear_algebra_unitriangular_scale R (s + 1) (ring_0 R) x =
            group_id(abc_decoder_g s R) /\
            oai_linear_algebra_unitriangular_scale R (s + 1) (ring_1 R) x = x`,
  SIMP_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_ZERO;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_ONE]);;

let ABC_DECODER_ORBIT_PROOF_MAP_SCALE_LIFT = prove
 (`!p s (R1:A ring) (R2:B ring) f c g.
        prime p /\ ~(p = 2) /\ ring_homomorphism(R1,R2) f /\
        c IN ring_carrier(abc_witt_w p s R1) /\
        g IN group_carrier(abc_decoder_g s integer_ring)
        ==> oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1)
              (oai_linear_algebra_unitriangular_scale (abc_witt_w p s R1) (s +
                  1) c
                 (oai_linear_algebra_unitriangular_map
                    (ring_of_int (abc_witt_w p s R1)) (s + 1) g)) =
            oai_linear_algebra_unitriangular_scale (abc_witt_w p s R2) (s + 1)
              (f o c)
              (oai_linear_algebra_unitriangular_map
                 (ring_of_int (abc_witt_w p s R2)) (s + 1) g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_witt_w p s (R1:A ring)`; `abc_witt_w p s (R2:B ring)`;
    `\w:num->A. (f:A->B) o w`; `s + 1`; `c:num->A`;
    `oai_linear_algebra_unitriangular_map
       (ring_of_int (abc_witt_w p s (R1:A ring))) (s + 1) g`]
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP_SCALE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_W_MAP] THEN
    ASM_SMT_TAC[ABC_DECODER_ORBIT_PROOF_LIFT_IN; abc_decoder_g;
      OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_MAP_LIFT]);;

let ABC_DECODER_ORBIT_PROOF_HAS_DEGREE_SCALE_LIFT = prove
 (`!p s (r:A ring) (w:X->real) c g.
        prime p /\ ~(p = 2) /\
        c IN ring_carrier(abc_witt_w p s (poly_ring r (:X))) /\
        abc_witt_w_deg p s r w (&1) c /\
        g IN group_carrier(abc_decoder_g s integer_ring)
        ==> abc_decoder_normal_form_has_degree p s r w
              (oai_linear_algebra_unitriangular_scale
                 (abc_witt_w p s (poly_ring r (:X))) (s + 1) c
                 (oai_linear_algebra_unitriangular_map
                    (ring_of_int (abc_witt_w p s (poly_ring r (:X)))) (s + 1)
                        g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_decoder_normal_form_has_degree;
    FORALL_PAIR_THM; IN_ABC_DECODER_ROOT] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[abc_decoder_entry; abc_decoder_root_step;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_APPLY;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP_APPLY;
    ARITH_RULE `i < j /\ j <= s ==> i < s + 1 /\ j < s + 1`] THEN
  SUBGOAL_THEN `&(j - i) = &(j - i) * &1 + &0` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[ABC_WITT_W_DEG_MUL; ABC_WITT_W_DEG_POW; RING_POW; RING_OF_INT;
    ABC_DECODER_ORBIT_PROOF_DEG_INT]);;

let ABC_DECODER_ORBIT_PROOF_PATH_EVAL = prove
 (`!p s (r:A ring)
     (f:((((num#num)#num)option->num)->A)->(((num#num)#num->num)->A)) c g i.
        prime p /\ ~(p = 2) /\
        ring_homomorphism(poly_ring r (:((num#num)#num)option),poly_ring r
            (:(num#num)#num)) f /\
        c IN ring_carrier(abc_witt_w p s (poly_ring r
            (:((num#num)#num)option))) /\
        (!v. f (poly_var r (SOME v)) = poly_var r v) /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        i IN abc_decoder_slot s
        ==> f (abc_decoder_normal_form_coords
                (abc_decoder_normal_form_n p s (poly_ring r
                    (:((num#num)#num)option))
                   (group_mul(abc_decoder_g s
                                (abc_witt_w p s (poly_ring r
                                    (:((num#num)#num)option))))
                      (oai_linear_algebra_unitriangular_scale
                         (abc_witt_w p s (poly_ring r
                             (:((num#num)#num)option))) (s + 1) c
                         (oai_linear_algebra_unitriangular_map
                            (ring_of_int (abc_witt_w p s
                               (poly_ring r (:((num#num)#num)option)))) (s +
                                   1) g))
                      (abc_decoder_normal_form_cell p s (poly_ring r
                          (:((num#num)#num)option))
                         (\v. poly_var r (SOME v))))) i) =
            abc_decoder_normal_form_coords
              (abc_decoder_normal_form_n p s (poly_ring r (:(num#num)#num))
                 (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r
                     (:(num#num)#num))))
                    (oai_linear_algebra_unitriangular_scale
                       (abc_witt_w p s (poly_ring r (:(num#num)#num))) (s + 1)
                           (f o c)
                       (oai_linear_algebra_unitriangular_map
                          (ring_of_int (abc_witt_w p s (poly_ring r
                              (:(num#num)#num))))
                          (s + 1) g))
                    (abc_decoder_normal_form_cell p s (poly_ring r
                        (:(num#num)#num))
                       (poly_var r)))) i`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_NORMAL_FORM_MAP_COORDS o
    lhand o snd) THEN
  ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_MAP_N_CELL;
    ABC_DECODER_ORBIT_PROOF_MAP_SCALE_LIFT; POLY_VAR_UNIV;
    ABC_DECODER_ORBIT_PROOF_SCALE_IN; ABC_DECODER_ORBIT_PROOF_LIFT_IN;
    ETA_AX]);;

let ABC_DECODER_ORBIT_PROOF_EVAL_HOM = prove
 (`!(r:A ring) a.
        a IN ring_carrier(poly_ring r (:(num#num)#num))
        ==> ring_homomorphism(poly_ring r (:((num#num)#num)option),
                              poly_ring r (:(num#num)#num))
              (poly_extend (r,poly_ring r (:(num#num)#num)) (poly_const r)
                 (abc_decoder_option_elim a (poly_var r)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; IN_UNIV] THEN
  MATCH_MP_TAC option_INDUCT THEN
  ASM_REWRITE_TAC[abc_decoder_option_elim; POLY_VAR_UNIV]);;

let ABC_DECODER_ORBIT_PROOF_EVAL_VAR = prove
 (`!(r:A ring) a i.
        a IN ring_carrier(poly_ring r (:(num#num)#num))
        ==> poly_extend (r,poly_ring r (:(num#num)#num)) (poly_const r)
              (abc_decoder_option_elim a (poly_var r)) (poly_var r NONE) = a /\
            poly_extend (r,poly_ring r (:(num#num)#num)) (poly_const r)
              (abc_decoder_option_elim a (poly_var r)) (poly_var r (SOME i)) =
            poly_var r i`,
  ASM_SMT_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
    abc_decoder_option_elim; POLY_VAR_UNIV]);;

let ABC_DECODER_ORBIT_PROOF_TRI = prove
 (`!p s g n m.
     prime p /\ ~(p = 2) /\
     g IN group_carrier(abc_decoder_g s integer_ring) /\
     monomial_vars n SUBSET abc_decoder_slot s /\
     monomial_vars m SUBSET abc_decoder_slot s /\
     abc_witt_weight (abc_decoder_carnot p) n <=
     abc_witt_weight (abc_decoder_carnot p) m
     ==> poly_extend (integer_mod_ring p,poly_ring (integer_mod_ring p)
         (:(num#num)#num)) (poly_const (integer_mod_ring p))
           (\v. abc_decoder_normal_form_coords (abc_decoder_normal_form_n p s
               (poly_ring (integer_mod_ring p) (:(num#num)#num))
               (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring
               (integer_mod_ring p) (:(num#num)#num))))
               (oai_linear_algebra_unitriangular_map (ring_of_int (abc_witt_w
               p s (poly_ring (integer_mod_ring p) (:(num#num)#num)))) (s + 1)
               g) (abc_decoder_normal_form_cell p s (poly_ring
               (integer_mod_ring p) (:(num#num)#num)) (poly_var
               (integer_mod_ring p))))) v)
           (tr_mv_polynomial_monomial (integer_mod_ring p) n
              (ring_1 (integer_mod_ring p))) m =
         if n = m then ring_1 (integer_mod_ring p) else ring_0
             (integer_mod_ring p)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_DECODER_OPTION_TRI THEN
  MAP_EVERY EXISTS_TAC
   [`abc_decoder_slot s`; `abc_decoder_carnot p`;
    `\i. abc_decoder_normal_form_coords (abc_decoder_normal_form_n p s
        (poly_ring (integer_mod_ring p) (:((num#num)#num)option))
        (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring (integer_mod_ring
        p) (:((num#num)#num)option)))) (oai_linear_algebra_unitriangular_scale
        (abc_witt_w p s (poly_ring (integer_mod_ring p)
        (:((num#num)#num)option))) (s + 1) (abc_witt_w_teich (poly_ring
        (integer_mod_ring p) (:((num#num)#num)option)) s (poly_var
        (integer_mod_ring p) NONE)) (oai_linear_algebra_unitriangular_map
        (ring_of_int (abc_witt_w p s (poly_ring (integer_mod_ring p)
        (:((num#num)#num)option)))) (s + 1) g)) (abc_decoder_normal_form_cell p
        s (poly_ring (integer_mod_ring p) (:((num#num)#num)option)) (\v.
        poly_var (integer_mod_ring p) (SOME v))))) i`] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (integer_mod_ring p)
      (:((num#num)#num)option)`] ABC_WITT_W_TEICH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `poly_var (integer_mod_ring p)
      (NONE:((num#num)#num)option)` o CONJUNCT1) THEN
  REWRITE_TAC[POLY_VAR_UNIV] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FINITE_SUBSET; FINITE_ABC_DECODER_SLOT] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `i:(num#num)#num` THEN DISCH_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_COORDS_SUBRING THEN
    ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_SCALE_IN;
        ABC_DECODER_ORBIT_PROOF_LIFT_IN; POLY_VAR; IN_INSERT; IN_IMAGE; ISPECL
        [`p:num`; `s:num`; `poly_ring (integer_mod_ring p)
        (:((num#num)#num)option)`; `poly_ring (integer_mod_ring p)
        (:((num#num)#num)option)`] ABC_DECODER_ORBIT_PROOF_MAP_SCALE_LIFT;
        ABC_DECODER_ORBIT_PROOF_RHO_HOM; ABC_DECODER_ORBIT_PROOF_RHO_TEICH] THEN
    MESON_TAC[];
    MATCH_MP_TAC ABC_DECODER_NORMAL_FORM_HAS_DEGREE_ON_SLOT THEN
    EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_DECODER_NORMAL_FORM_HAS_DEGREE_NORMAL THEN
    ASM_SMT_TAC[GROUP_MUL; ABC_DECODER_ORBIT_PROOF_SCALE_IN;
      ABC_DECODER_ORBIT_PROOF_LIFT_IN; ABC_DECODER_NORMAL_FORM_CELL_IN;
      POLY_VAR_UNIV; ABC_DECODER_NORMAL_FORM_HAS_DEGREE_MUL;
      ABC_DECODER_ORBIT_PROOF_HAS_DEGREE_SCALE_LIFT; ABC_WITT_W_DEG_TEICH;
      ABC_DECODER_NORMAL_FORM_HAS_DEGREE_CELL; ABC_WITT_DEG_X;
      abc_decoder_option_elim];
    ALL_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_ORBIT_PROOF_PATH_EVAL o lhand
      o snd) THEN
  ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_EVAL_HOM;
      ABC_DECODER_ORBIT_PROOF_EVAL_VAR; ABC_DECODER_ORBIT_PROOF_POLY_0_IN;
      ABC_DECODER_ORBIT_PROOF_POLY_1_IN; ISPECL [`poly_ring (integer_mod_ring p)
      (:((num#num)#num)option)`; `poly_ring (integer_mod_ring p)
      (:(num#num)#num)`] ABC_WITT_W_MAP_TEICH; REWRITE_RULE[POLY_RING_CLAUSES]
      (ISPECL [`p:num`; `s:num`; `poly_ring (integer_mod_ring p)
      (:(num#num)#num)`] ABC_WITT_W_TEICH);
      ABC_DECODER_ORBIT_PROOF_SCALE_ZERO_ONE; ABC_DECODER_ORBIT_PROOF_LIFT_IN;
      GROUP_MUL_LID; ABC_DECODER_NORMAL_FORM_CELL_IN; POLY_VAR_UNIV;
      ABC_DECODER_NORMAL_FORM_N_CELL; ABC_DECODER_NORMAL_FORM_COORDS_CELL]);;

(* ------------------------------------------------------------------------- *)
(* Substitution into a translate: putting the normal-form coordinates of a   *)
(* matrix M for the variables of the translate of the cell by g gives the    *)
(* normal form of g M. Stated for a homomorphism f that agrees with the      *)
(* substitution on the polynomials in the slot variables.                    *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PROOF_SUBST_TRANS = prove
 (`!p s (r:A ring) g (M:num->num->num->(X->num)->A).
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        M IN group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
        ==> ?f. (!q. q IN ring_carrier(poly_ring r (abc_decoder_slot s))
                     ==> poly_extend (r,poly_ring r (:X)) (poly_const r)
                           (abc_decoder_normal_form_coords
                              (abc_decoder_normal_form_n p s
                                 (poly_ring r (:X)) M)) q = f q) /\
                oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1)
                  (abc_decoder_normal_form_n p s (poly_ring r (:(num#num)#num))
                     (group_mul(abc_decoder_g s
                        (abc_witt_w p s (poly_ring r (:(num#num)#num))))
                        (oai_linear_algebra_unitriangular_map
                           (ring_of_int
                              (abc_witt_w p s (poly_ring r (:(num#num)#num))))
                           (s + 1) g)
                        (abc_decoder_normal_form_cell p s
                           (poly_ring r (:(num#num)#num)) (poly_var r)))) =
                abc_decoder_normal_form_n p s (poly_ring r (:X))
                  (group_mul
                     (abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
                     (oai_linear_algebra_unitriangular_map
                        (ring_of_int (abc_witt_w p s (poly_ring r (:X))))
                        (s + 1) g) M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN abc_decoder_slot s
        ==> abc_decoder_normal_form_coords
              (abc_decoder_normal_form_n p s (poly_ring r (:X)) M) v IN
            ring_carrier(poly_ring (r:A ring) (:X))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_COORDS_IN THEN
    ASM_MESON_TAC[ABC_DECODER_NORMAL_FORM_N_IN];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = poly_extend (r,poly_ring r (:X)) (poly_const r)
          (\v. if v IN abc_decoder_slot s
               then abc_decoder_normal_form_coords
                      (abc_decoder_normal_form_n p s (poly_ring (r:A ring) (:X))
                         M) v
               else poly_0 r)` THEN
  EXISTS_TAC `f:(((num#num)#num->num)->A)->(X->num)->A` THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (poly_ring r (:(num#num)#num),poly_ring (r:A ring) (:X)) f /\
    (!v. v IN abc_decoder_slot s
         ==> f (poly_var r v) =
             abc_decoder_normal_form_coords
               (abc_decoder_normal_form_n p s (poly_ring r (:X)) M) v)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND;
     RING_HOMOMORPHISM_POLY_CONST; ABC_DECODER_ORBIT_PROOF_POLY_0_IN;
     POLY_EXTEND_VAR];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SMT_TAC[POLY_EXTEND_EQ];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:(num#num)#num)`;
              `poly_ring (r:A ring) (:X)`] ABC_DECODER_ORBIT_PROOF_MAP_N_CELL) o
    lhand o snd) THEN
  ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_LIFT_IN; POLY_VAR_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_MAP_LIFT;
    GSYM ABC_DECODER_NORMAL_FORM_N_MUL_N; ABC_DECODER_ORBIT_PROOF_LIFT_IN;
    RING_CHAR_POLY_RING] THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_CELL_COORDS_N;
    ABC_DECODER_ORBIT_PROOF_CELL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The center: undo a mask, then read the center.                            *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PROOF_CENTER = prove
 (`!p s g.
     prime p /\ ~(p = 2) /\ ~(s = 0) /\
     g IN group_carrier(abc_decoder_g s integer_ring)
     ==> ?theta:num->((num#num)#num->num)->int.
           theta IN ring_carrier(abc_witt_w p s
                      (poly_ring (integer_mod_ring p) (abc_decoder_slot s))) /\
           abc_witt_w_deg p s (integer_mod_ring p) (abc_decoder_carnot p) (&s)
             theta /\
           !y. poly_extend (integer_mod_ring p,poly_ring (integer_mod_ring p)
               (:(num#num)#num))
                 (poly_const (integer_mod_ring p))
                 (\v. abc_decoder_normal_form_coords
                     (abc_decoder_normal_form_n p s (poly_ring
                     (integer_mod_ring p) (:(num#num)#num))
                     (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring
                     (integer_mod_ring p) (:(num#num)#num))))
                     (oai_linear_algebra_unitriangular_map (ring_of_int
                     (abc_witt_w p s (poly_ring (integer_mod_ring p)
                     (:(num#num)#num)))) (s + 1) (group_mul(abc_decoder_g s
                     integer_ring) g (abc_decoder_central integer_ring s y)))
                     (abc_decoder_normal_form_cell p s (poly_ring
                     (integer_mod_ring p) (:(num#num)#num)) (poly_var
                     (integer_mod_ring p))))) v) o theta =
               ring_add (abc_witt_w p s (poly_ring (integer_mod_ring p)
                   (:(num#num)#num))) (ring_of_int (abc_witt_w p s (poly_ring
                   (integer_mod_ring p) (:(num#num)#num))) y)
                 (abc_decoder_center_var p s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv(abc_decoder_g s integer_ring) g IN
    group_carrier(abc_decoder_g s integer_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `integer_mod_ring p`; `abc_decoder_slot s`;
    `poly_var (integer_mod_ring p):(num#num)#num->((num#num)#num->num)->int`;
    `group_inv(abc_decoder_g s integer_ring) g`]
   ABC_DECODER_ORBIT_PROOF_TRANS_SUBRING) THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `integer_mod_ring p`; `abc_decoder_carnot p`;
    `poly_var (integer_mod_ring p):(num#num)#num->((num#num)#num->num)->int`;
    `group_inv(abc_decoder_g s integer_ring) g`]
   ABC_DECODER_ORBIT_PROOF_TRANS_HAS_DEGREE) THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `integer_mod_ring p`;
    `poly_var (integer_mod_ring p):(num#num)#num->((num#num)#num->num)->int`;
    `group_inv(abc_decoder_g s integer_ring) g`]
   ABC_DECODER_ORBIT_PROOF_TRANS_IN) THEN
  ASM_SIMP_TAC[POLY_VAR; POLY_VAR_UNIV; ABC_WITT_DEG_X; REAL_LE_REFL] THEN
  ABBREV_TAC
   `th = abc_decoder_normal_form_n p s
           (poly_ring (integer_mod_ring p) (:(num#num)#num))
           (group_mul(abc_decoder_g s (abc_witt_w p s
              (poly_ring (integer_mod_ring p) (:(num#num)#num))))
              (oai_linear_algebra_unitriangular_map (ring_of_int (abc_witt_w p s
                 (poly_ring (integer_mod_ring p) (:(num#num)#num)))) (s + 1)
                 (group_inv(abc_decoder_g s integer_ring) g))
              (abc_decoder_normal_form_cell p s
                 (poly_ring (integer_mod_ring p) (:(num#num)#num))
                 (poly_var (integer_mod_ring p))))` THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "deg") THEN
  DISCH_THEN(LABEL_TAC "sub") THEN
  EXISTS_TAC
   `abc_decoder_entry (th:num->num->num->((num#num)#num->num)->int)
      (abc_decoder_root_top s)` THEN
  SUBGOAL_THEN
   `abc_decoder_entry (th:num->num->num->((num#num)#num->num)->int)
      (abc_decoder_root_top s) IN
    ring_carrier(abc_witt_w p s
      (poly_ring (integer_mod_ring p) (:(num#num)#num)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_ENTRY_IN_CARRIER; ABC_DECODER_ROOT_TOP_IN];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_W_CARRIER] THEN
    MP_TAC(ISPECL
     [`p:num`; `s:num`; `poly_ring (integer_mod_ring p) (:(num#num)#num)`;
      `abc_decoder_entry (th:num->num->num->((num#num)#num->num)->int)
         (abc_decoder_root_top s)`] ABC_WITT_W_SLOT_GE) THEN
    ASM_REWRITE_TAC[el 1 (CONJUNCTS POLY_RING_CLAUSES)] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `s <= (j:num)` THEN
    ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_POLY_0_IN] THEN
    REMOVE_THEN "sub" (MP_TAC o SPEC `abc_decoder_slot_central s j`) THEN
    ASM_SIMP_TAC[ABC_DECODER_SLOT_CENTRAL_IN; GSYM NOT_LE;
      abc_decoder_normal_form_coords; abc_decoder_slot_central];
    ASM_SMT_TAC[abc_decoder_normal_form_has_degree; ABC_DECODER_ROOT_TOP_IN;
      abc_decoder_root_step; abc_decoder_root_top];
    DISCH_TAC THEN X_GEN_TAC `y:int` THEN
    SUBGOAL_THEN
     `abc_decoder_central integer_ring s y IN
      group_carrier(abc_decoder_g s integer_ring)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABC_DECODER_CENTRAL_IN; INTEGER_RING; IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`p:num`; `s:num`; `integer_mod_ring p`;
      `group_inv(abc_decoder_g s integer_ring) g`;
      `group_mul(abc_decoder_g s (abc_witt_w p s
          (poly_ring (integer_mod_ring p) (:(num#num)#num))))
         (oai_linear_algebra_unitriangular_map (ring_of_int (abc_witt_w p s
            (poly_ring (integer_mod_ring p) (:(num#num)#num)))) (s + 1)
            (group_mul(abc_decoder_g s integer_ring) g
               (abc_decoder_central integer_ring s y)))
         (abc_decoder_normal_form_cell p s
            (poly_ring (integer_mod_ring p) (:(num#num)#num))
            (poly_var (integer_mod_ring p)))`]
     ABC_DECODER_ORBIT_PROOF_SUBST_TRANS) THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING_CHAR; GROUP_MUL; POLY_VAR_UNIV;
                 ABC_DECODER_ORBIT_PROOF_LIFT_IN;
                 ABC_DECODER_NORMAL_FORM_CELL_IN] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `f:(((num#num)#num->num)->int)->((num#num)#num->num)->int`
     (CONJUNCTS_THEN2 (LABEL_TAC "feq") MP_TAC)) THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `\m:num->num->num->((num#num)#num->num)->int.
          abc_decoder_entry m (abc_decoder_root_top s)`) THEN
    ASM_SIMP_TAC[ABC_DECODER_ENTRY_MAP; ABC_DECODER_ROOT_TOP_IN;
      GROUP_MUL_ASSOC; GSYM ABC_DECODER_ORBIT_PROOF_LIFT_MUL; GROUP_MUL;
      GROUP_MUL_LINV; GROUP_MUL_LID; ABC_DECODER_ORBIT_PROOF_LIFT_IN;
      POLY_VAR_UNIV; ABC_DECODER_NORMAL_FORM_CELL_IN;
      ABC_DECODER_ORBIT_PROOF_LIFT_CENTRAL;
      ABC_DECODER_NORMAL_FORM_IS_L_N_EQ_SELF;
      ABC_DECODER_NORMAL_FORM_IS_L_CENTRAL_MUL; RING_OF_INT;
      ABC_DECODER_NORMAL_FORM_IS_L_CELL; ABC_DECODER_CENTRAL_IN;
      ABC_DECODER_ENTRY_CENTRAL_MUL] THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(f:(((num#num)#num->num)->int)->((num#num)#num->num)->int) o
      abc_decoder_entry (th:num->num->num->((num#num)#num->num)->int)
        (abc_decoder_root_top s)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; o_THM; ETA_AX; ABC_WITT_W_SLOT_IN_CARRIER];
      ASM_REWRITE_TAC[]] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[abc_decoder_normal_form_cell;
      ABC_DECODER_ENTRY_OF_ENTRY; ABC_DECODER_ROOT_TOP_IN] THEN
    REWRITE_TAC[abc_decoder_center_var; abc_witt_w_mk; FUN_EQ_THM;
                abc_decoder_root_step; abc_decoder_root_top;
                abc_decoder_slot_central; SUB_0] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The change of increment: compare the points of g simple(z) and            *)
(* g simple(x) by moving the discrepancy into the increment.                 *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PROOF_MAP_SIMPLE_W = prove
 (`!p s (R1:A ring) (R2:B ring) f i z.
        prime p /\ ~(p = 2) /\ ring_homomorphism(R1,R2) f /\ i < s /\
        z IN ring_carrier(abc_witt_w p s R1)
        ==> oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1)
              (abc_decoder_simple (abc_witt_w p s R1) s i z) =
            abc_decoder_simple (abc_witt_w p s R2) s i (f o z)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_DECODER_MAP_SIMPLE THEN
  ASM_SIMP_TAC[ABC_WITT_W_MAP]);;

let ABC_DECODER_ORBIT_PROOF_CHANGE = prove
 (`!p s (w:X->real) g i x D u z.
     prime p /\ ~(p = 2) /\ ~(s = 0) /\
     g IN group_carrier(abc_decoder_g s integer_ring) /\ i < s /\
     (!j. &0 <= w j) /\
     D IN group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring
         (integer_mod_ring p) (:X)))) /\
     abc_decoder_normal_form_is_small p s (integer_mod_ring p) w D /\
     u IN ring_carrier(abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))) /\
     abc_witt_w_low p s (integer_mod_ring p) w (&1) u /\
     z IN ring_carrier(abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))) /\
     z 0 = ring_add (poly_ring (integer_mod_ring p) (:X)) (ring_of_int
         (poly_ring (integer_mod_ring p) (:X)) x) (u 0)
     ==> (!v. v IN abc_decoder_slot s
              ==> abc_witt_low (integer_mod_ring p) w (abc_decoder_small_wt p v)
                    ((\v:(num#num)#num. abc_decoder_normal_form_coords
                        (abc_decoder_normal_form_n p s (poly_ring
                        (integer_mod_ring p) (:X)) (group_mul(abc_decoder_g s
                        (abc_witt_w p s (poly_ring (integer_mod_ring p)
                        (:X)))) (abc_decoder_simple (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X))) s i u)
                        (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X)))) (group_mul(abc_decoder_g
                        s (abc_witt_w p s (poly_ring (integer_mod_ring p)
                        (:X)))) (abc_decoder_simple (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X))) s i (ring_sub (abc_witt_w
                        p s (poly_ring (integer_mod_ring p) (:X))) z (ring_add
                        (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))
                        (ring_of_int (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X))) x) u))) D)
                        (group_inv(abc_decoder_g s (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X)))) (abc_decoder_simple
                        (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))
                        s i (ring_sub (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X))) z (ring_add (abc_witt_w p
                        s (poly_ring (integer_mod_ring p) (:X))) (ring_of_int
                        (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))
                        x) u))))))) v) v)) /\
         (!v. v IN abc_decoder_slot s
              ==> abc_decoder_normal_form_coords
                    (abc_decoder_normal_form_n p s (poly_ring
                        (integer_mod_ring p) (:X)) (group_mul(abc_decoder_g s
                        (abc_witt_w p s (poly_ring (integer_mod_ring p)
                        (:X)))) (group_mul(abc_decoder_g s (abc_witt_w p s
                        (poly_ring (integer_mod_ring p) (:X))))
                        (oai_linear_algebra_unitriangular_map (ring_of_int
                        (abc_witt_w p s (poly_ring (integer_mod_ring p)
                        (:X)))) (s + 1) g) (abc_decoder_simple (abc_witt_w p s
                        (poly_ring (integer_mod_ring p) (:X))) s i z)) D)) v =
                  poly_extend (integer_mod_ring p,poly_ring (integer_mod_ring
                      p) (:X))
                    (poly_const (integer_mod_ring p)) ((\v:(num#num)#num.
                        abc_decoder_normal_form_coords
                        (abc_decoder_normal_form_n p s (poly_ring
                        (integer_mod_ring p) (:X)) (group_mul(abc_decoder_g s
                        (abc_witt_w p s (poly_ring (integer_mod_ring p)
                        (:X)))) (abc_decoder_simple (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X))) s i u)
                        (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X)))) (group_mul(abc_decoder_g
                        s (abc_witt_w p s (poly_ring (integer_mod_ring p)
                        (:X)))) (abc_decoder_simple (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X))) s i (ring_sub (abc_witt_w
                        p s (poly_ring (integer_mod_ring p) (:X))) z (ring_add
                        (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))
                        (ring_of_int (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X))) x) u))) D)
                        (group_inv(abc_decoder_g s (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X)))) (abc_decoder_simple
                        (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))
                        s i (ring_sub (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:X))) z (ring_add (abc_witt_w p
                        s (poly_ring (integer_mod_ring p) (:X))) (ring_of_int
                        (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))
                        x) u))))))) v))
                    (abc_decoder_normal_form_coords (abc_decoder_normal_form_n
                        p s (poly_ring (integer_mod_ring p) (:(num#num)#num))
                        (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring
                        (integer_mod_ring p) (:(num#num)#num))))
                        (oai_linear_algebra_unitriangular_map (ring_of_int
                        (abc_witt_w p s (poly_ring (integer_mod_ring p)
                        (:(num#num)#num)))) (s + 1) (group_mul(abc_decoder_g s
                        integer_ring) g (abc_decoder_simple integer_ring s i
                        x))) (abc_decoder_normal_form_cell p s (poly_ring
                        (integer_mod_ring p) (:(num#num)#num)) (poly_var
                        (integer_mod_ring p))))) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))) z
      (ring_add (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))
         (ring_of_int
            (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))) x) u) 0 =
    ring_0 (poly_ring (integer_mod_ring p) (:X))`
  MP_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_BASE; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_ADD;
     RING_HOMOMORPHISM_RING_OF_INT; RING_ADD; RING_OF_INT; RING_SUB_REFL];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_sub (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))) z
          (ring_add (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))
             (ring_of_int
                (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))) x) u)`
  THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `c IN ring_carrier(abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_ADD; RING_OF_INT];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = abc_decoder_simple
          (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))) s i c` THEN
  SUBGOAL_THEN
   `h IN group_carrier(abc_decoder_g s
           (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))) /\
    abc_decoder_simple
      (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))) s i u IN
    group_carrier(abc_decoder_g s
      (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))) /\
    abc_decoder_normal_form_is_h (poly_ring (integer_mod_ring p) (:X)) s h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_SIMPLE_IN; ABC_DECODER_NORMAL_FORM_IS_H_SIMPLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul(abc_decoder_g s integer_ring) g
      (abc_decoder_simple integer_ring s i x) IN
    group_carrier(abc_decoder_g s integer_ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; ABC_DECODER_SIMPLE_IN; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  ABBREV_TAC
   `dl = group_mul(abc_decoder_g s
           (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))))
          (abc_decoder_simple
             (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))) s i u)
          (group_mul(abc_decoder_g s
              (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))))
             (group_mul(abc_decoder_g s
                 (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))) h D)
             (group_inv(abc_decoder_g s
                 (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))) h))`
  THEN
  POP_ASSUM(LABEL_TAC "dl") THEN
  SUBGOAL_THEN
   `dl IN group_carrier(abc_decoder_g s
            (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))) /\
    abc_decoder_normal_form_is_small p s (integer_mod_ring p) (w:X->real) dl`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; ABC_DECODER_NORMAL_FORM_IS_SMALL_MUL; GROUP_INV;
     ABC_DECODER_NORMAL_FORM_IS_SMALL_SIMPLE;
     ABC_DECODER_NORMAL_FORM_IS_SMALL_CONJ];
    ALL_TAC] THEN
  ABBREV_TAC
   `gx = group_mul(abc_decoder_g s integer_ring) g
           (abc_decoder_simple integer_ring s i x)` THEN
  POP_ASSUM(LABEL_TAC "gx") THEN
  CONJ_TAC THEN X_GEN_TAC `v:(num#num)#num` THEN DISCH_TAC THEN
  REWRITE_TAC[ETA_AX] THENL
   [ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_IS_SMALL_ON_SLOT;
      ABC_DECODER_NORMAL_FORM_IS_SMALL_NORMAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `integer_mod_ring p`; `gx:num->num->int`;
                 `dl:num->num->num->(X->num)->int`]
    ABC_DECODER_ORBIT_PROOF_SUBST_TRANS) THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(((num#num)#num->num)->int)->(X->num)->int`
   (CONJUNCTS_THEN2
     (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o rand o snd))
     ASSUME_TAC)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_TRANS_SUBRING THEN
    ASM_SIMP_TAC[POLY_VAR];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPEC `s:num` ABC_DECODER_NORMAL_FORM_MAP_COORDS) o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM ABC_DECODER_NORMAL_FORM_N_MUL_RIGHT; GROUP_MUL;
    ABC_DECODER_ORBIT_PROOF_LIFT_IN; RING_CHAR_POLY_RING;
    INTEGER_MOD_RING_CHAR] THEN AP_TERM_TAC THEN
  REMOVE_THEN "dl" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "gx" (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `z = ring_add (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))
          (ring_add (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X)))
             (ring_of_int
                (abc_witt_w p s (poly_ring (integer_mod_ring p) (:X))) x) u)
          c`
  SUBST1_TAC THENL
   [EXPAND_TAC "c" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(RING_RULE `ring_add r a (ring_sub r b a):A = b`) THEN
    ASM_SIMP_TAC[RING_ADD; RING_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_DECODER_SIMPLE_ADD; RING_ADD; RING_OF_INT;
               ABC_DECODER_ORBIT_PROOF_LIFT_MUL; ABC_DECODER_SIMPLE_IN;
               INTEGER_RING; IN_UNIV; ABC_DECODER_ORBIT_PROOF_LIFT_SIMPLE]
  THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul G (group_mul G a (group_mul G (group_mul G b c) h)) d:A =
    group_mul G (group_mul G (group_mul G a b) (group_mul G c
      (group_mul G (group_mul G h d) (group_inv G h)))) h`) THEN
  ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_LIFT_IN; ABC_DECODER_SIMPLE_IN;
               RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Substitutions fix the conjugated increment of                             *)
(* ABC_DECODER_ORBIT_PROOF_CHANGE.                                           *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PROOF_Z_MAP = prove
 (`!p s (R1:A ring) (R2:B ring) f t a.
        prime p /\ ~(p = 2) /\ ring_homomorphism(R1,R2) f /\
        a IN ring_carrier R1
        ==> f o ring_add (abc_witt_w p s R1) (ring_of_int (abc_witt_w p s R1) t)
                  (abc_witt_w_teich R1 s a) =
            ring_add (abc_witt_w p s R2) (ring_of_int (abc_witt_w p s R2) t)
              (abc_witt_w_teich R2 s (f a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `R1:A ring`; `R2:B ring`; `f:A->B`]
    ABC_WITT_W_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`ring_of_int (abc_witt_w p s (R1:A ring)) t`;
    `abc_witt_w_teich (R1:A ring) s a`] o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  ASM_SIMP_TAC[RING_OF_INT; ABC_WITT_W_TEICH; ABC_DECODER_ORBIT_PROOF_W_MAP_INT;
    ABC_WITT_W_MAP_TEICH]);;

let ABC_DECODER_ORBIT_PROOF_RHO_Z = prove
 (`!p s (r:A ring) (tt:X->bool) t a.
        prime p /\ ~(p = 2) /\ a IN ring_carrier(poly_ring r tt)
        ==> ring_add (abc_witt_w p s (poly_ring r (:X)))
              (ring_of_int (abc_witt_w p s (poly_ring r (:X))) t)
              (abc_witt_w_teich (poly_ring r (:X)) s a) IN
            ring_carrier(abc_witt_w p s (poly_ring r (:X))) /\
            poly_extend (r,poly_ring r (:X)) (poly_const r)
              (\v. if v IN tt then poly_var r v else poly_0 r) o
            ring_add (abc_witt_w p s (poly_ring r (:X)))
              (ring_of_int (abc_witt_w p s (poly_ring r (:X))) t)
              (abc_witt_w_teich (poly_ring r (:X)) s a) =
            ring_add (abc_witt_w p s (poly_ring r (:X)))
              (ring_of_int (abc_witt_w p s (poly_ring r (:X))) t)
              (abc_witt_w_teich (poly_ring r (:X)) s a)`,
  ASM_SMT_TAC[POLY_RING_MONO; SUBSET_UNIV; RING_ADD; RING_OF_INT;
    ABC_WITT_W_TEICH; ABC_DECODER_ORBIT_PROOF_Z_MAP;
    ABC_DECODER_ORBIT_PROOF_RHO_HOM; ABC_DECODER_ORBIT_PROOF_RHO_FIX]);;

let ABC_DECODER_ORBIT_PROOF_Z_EVAL = prove
 (`!p s (r:A ring) (f:((Y->num)->A)->((Z->num)->A)) t q.
        prime p /\ ~(p = 2) /\
        ring_homomorphism(poly_ring r (:Y),poly_ring r (:Z)) f /\
        (!c. c IN ring_carrier r ==> f (poly_const r c) = poly_const r c) /\
        q IN ring_carrier(poly_ring r (:Y))
        ==> f o ring_add (abc_witt_w p s (poly_ring r (:Y)))
                  (ring_of_int (abc_witt_w p s (poly_ring r (:Y))) t)
                  (abc_witt_w_teich (poly_ring r (:Y)) s
                     (ring_sub (poly_ring r (:Y)) q
                        (poly_const r (ring_of_int r t)))) =
            ring_add (abc_witt_w p s (poly_ring r (:Z)))
              (ring_of_int (abc_witt_w p s (poly_ring r (:Z))) t)
              (abc_witt_w_teich (poly_ring r (:Z)) s
                 (ring_sub (poly_ring r (:Z)) (f q)
                    (poly_const r (ring_of_int r t))))`,
  ASM_SMT_TAC[ABC_DECODER_ORBIT_PROOF_Z_MAP; RING_HOMOMORPHISM_SUB; RING_SUB;
    POLY_CONST; RING_OF_INT]);;

let ABC_DECODER_ORBIT_PROOF_DELTA_FIX = prove
 (`!p s (R:A ring) f i D u z c.
        prime p /\ ~(p = 2) /\ ring_homomorphism(R,R) f /\ i < s /\
        D IN group_carrier(abc_decoder_g s (abc_witt_w p s R)) /\
        u IN ring_carrier(abc_witt_w p s R) /\
        z IN ring_carrier(abc_witt_w p s R) /\
        c IN ring_carrier(abc_witt_w p s R) /\
        oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1) D = D /\
        f o u = u /\ f o z = z /\ f o c = c
        ==> oai_linear_algebra_unitriangular_map (\w. f o w) (s + 1)
              (group_mul(abc_decoder_g s (abc_witt_w p s R))
                 (abc_decoder_simple (abc_witt_w p s R) s i u)
                 (group_mul(abc_decoder_g s (abc_witt_w p s R))
                    (group_mul(abc_decoder_g s (abc_witt_w p s R))
                       (abc_decoder_simple (abc_witt_w p s R) s i
                          (ring_sub (abc_witt_w p s R) z
                             (ring_add (abc_witt_w p s R) c u))) D)
                    (group_inv(abc_decoder_g s (abc_witt_w p s R))
                       (abc_decoder_simple (abc_witt_w p s R) s i
                          (ring_sub (abc_witt_w p s R) z
                             (ring_add (abc_witt_w p s R) c u)))))) =
            group_mul(abc_decoder_g s (abc_witt_w p s R))
              (abc_decoder_simple (abc_witt_w p s R) s i u)
              (group_mul(abc_decoder_g s (abc_witt_w p s R))
                 (group_mul(abc_decoder_g s (abc_witt_w p s R))
                    (abc_decoder_simple (abc_witt_w p s R) s i
                       (ring_sub (abc_witt_w p s R) z
                          (ring_add (abc_witt_w p s R) c u))) D)
                 (group_inv(abc_decoder_g s (abc_witt_w p s R))
                    (abc_decoder_simple (abc_witt_w p s R) s i
                       (ring_sub (abc_witt_w p s R) z
                          (ring_add (abc_witt_w p s R) c u)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `R:A ring`; `R:A ring`; `f:A->A`]
    ABC_WITT_W_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `ring_sub (abc_witt_w p s (R:A ring)) z
        (ring_add (abc_witt_w p s R) c u) IN
      ring_carrier(abc_witt_w p s R) /\
      f o ring_sub (abc_witt_w p s R) z (ring_add (abc_witt_w p s R) c u) =
      ring_sub (abc_witt_w p s R) z (ring_add (abc_witt_w p s R) c u)`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_ADD;
                   REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_SUB th);
                   REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_ADD th)];
      ALL_TAC]) THEN
  ABBREV_TAC
   `cc = ring_sub (abc_witt_w p s (R:A ring)) z
           (ring_add (abc_witt_w p s R) c u)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_decoder_simple (abc_witt_w p s (R:A ring)) s i cc IN
    group_carrier(abc_decoder_g s (abc_witt_w p s R)) /\
    abc_decoder_simple (abc_witt_w p s R) s i u IN
    group_carrier(abc_decoder_g s (abc_witt_w p s R))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_DECODER_SIMPLE_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC(map (ISPECL [`p:num`; `s:num`; `R:A ring`; `R:A ring`])
    [ABC_DECODER_ORBIT_PROOF_MAP_PROD; ABC_DECODER_ORBIT_PROOF_MAP_INV;
     ABC_DECODER_ORBIT_PROOF_MAP_SIMPLE_W] @ [GROUP_MUL; GROUP_INV]));;

(* ------------------------------------------------------------------------- *)
(* The line: the elementary line anchored at the integer t.                  *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PROOF_POLY_ADD_IN = prove
 (`!(k:A ring) (s:V->bool) x y.
        x IN ring_carrier(poly_ring k s) /\ y IN ring_carrier(poly_ring k s)
        ==> poly_add k x y IN ring_carrier(poly_ring k s)`,
  ASM_SMT_TAC[RING_ADD; POLY_RING_CLAUSES]);;

let ABC_DECODER_ORBIT_PROOF_LINE_EVAL = prove
 (`!p s (r:A ring) (f:((Y->num)->A)->((Z->num)->A))
     (xy:(num#num)#num->(Y->num)->A) (xz:(num#num)#num->(Z->num)->A) c g i v.
        prime p /\ ~(p = 2) /\
        ring_homomorphism(poly_ring r (:Y),poly_ring r (:Z)) f /\
        c IN ring_carrier(abc_witt_w p s (poly_ring r (:Y))) /\
        (!v. v IN abc_decoder_slot s
             ==> xy v IN ring_carrier(poly_ring r (:Y)) /\ f (xy v) = xz v) /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\ i < s /\
        v IN abc_decoder_slot s
        ==> f (abc_decoder_normal_form_coords
                (abc_decoder_normal_form_n p s (poly_ring r (:Y))
                   (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r
                       (:Y))))
                      (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r
                          (:Y))))
                         (oai_linear_algebra_unitriangular_map
                            (ring_of_int (abc_witt_w p s (poly_ring r (:Y))))
                                (s + 1) g)
                         (abc_decoder_simple (abc_witt_w p s (poly_ring r
                             (:Y))) s i c))
                      (abc_decoder_normal_form_cell p s (poly_ring r (:Y))
                          xy))) v) =
            abc_decoder_normal_form_coords
                (abc_decoder_normal_form_n p s (poly_ring r (:Z))
                   (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r
                       (:Z))))
                      (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r
                          (:Z))))
                         (oai_linear_algebra_unitriangular_map
                            (ring_of_int (abc_witt_w p s (poly_ring r (:Z))))
                                (s + 1) g)
                         (abc_decoder_simple (abc_witt_w p s (poly_ring r
                             (:Z))) s i (f o c)))
                      (abc_decoder_normal_form_cell p s (poly_ring r (:Z))
                          xz))) v`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_NORMAL_FORM_MAP_COORDS o
    lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC(map (ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:Y)`;
      `poly_ring (r:A ring) (:Z)`])
    [ABC_DECODER_ORBIT_PROOF_MAP_N_CELL; ABC_DECODER_ORBIT_PROOF_MAP_PROD;
     ABC_DECODER_ORBIT_PROOF_MAP_LIFT; ABC_DECODER_ORBIT_PROOF_MAP_SIMPLE_W] @
    [GROUP_MUL; ABC_DECODER_ORBIT_PROOF_LIFT_IN; ABC_DECODER_SIMPLE_IN]) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_CELL_EQ THEN ASM_SIMP_TAC[]);;

let ABC_DECODER_ORBIT_PROOF_RING_ADD_SUB_CANCEL = prove
 (`!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_add r a (ring_sub r (ring_add r b c) a) = ring_add r b c`,
  MATCH_ACCEPT_TAC(RING_RULE
   `!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_add r a (ring_sub r (ring_add r b c) a) = ring_add r b c`));;

let ABC_DECODER_ORBIT_PROOF_LINE = prove
 (`!p s g i t.
   prime p /\ ~(p = 2) /\ ~(s = 0) /\
   g IN group_carrier(abc_decoder_g s integer_ring) /\ i < s
   ==> ?path:(num#num)#num->(((num#num)#num)option->num)->int.
        (!v. v IN abc_decoder_slot s
             ==> path v IN
                 ring_carrier(poly_ring (integer_mod_ring p)
                   (NONE INSERT IMAGE SOME (abc_decoder_slot s)))) /\
        (!v. v IN abc_decoder_slot s
             ==> abc_witt_deg (integer_mod_ring p)
                   (abc_decoder_option_elim (&1) (abc_decoder_carnot p))
                   (abc_decoder_carnot p v) (path v)) /\
        (!v. v IN abc_decoder_slot s
             ==> poly_extend (integer_mod_ring p,
                     poly_ring (integer_mod_ring p) (:(num#num)#num))
                   (poly_const (integer_mod_ring p))
                   (abc_decoder_option_elim
                      (poly_const (integer_mod_ring p)
                         (ring_of_int (integer_mod_ring p) t))
                      (poly_var (integer_mod_ring p)))
                   (path v) =
                 abc_decoder_normal_form_coords (abc_decoder_normal_form_n p s
                     (poly_ring (integer_mod_ring p) (:(num#num)#num))
                     (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring
                     (integer_mod_ring p) (:(num#num)#num))))
                     (oai_linear_algebra_unitriangular_map (ring_of_int
                     (abc_witt_w p s (poly_ring (integer_mod_ring p)
                     (:(num#num)#num)))) (s + 1) (group_mul(abc_decoder_g s
                     integer_ring) g (abc_decoder_simple integer_ring s i t)))
                     (abc_decoder_normal_form_cell p s (poly_ring
                     (integer_mod_ring p) (:(num#num)#num)) (poly_var
                     (integer_mod_ring p))))) v) /\
        (!x. ?change:(num#num)#num->(((num#num)#num)option->num)->int.
               (!v. v IN abc_decoder_slot s
                    ==> change v IN ring_carrier(poly_ring
                          (integer_mod_ring p)
                          (NONE INSERT IMAGE SOME (abc_decoder_slot s)))) /\
               (!v. v IN abc_decoder_slot s
                    ==> abc_witt_low (integer_mod_ring p)
                          (abc_decoder_option_elim (&1)
                             (abc_decoder_small_wt p))
                          (abc_decoder_small_wt p v) (change v)) /\
               (!v. v IN abc_decoder_slot s
                    ==> poly_extend (integer_mod_ring p,
                          poly_ring (integer_mod_ring p)
                                    (:((num#num)#num)option))
                          (poly_const (integer_mod_ring p))
                          (abc_decoder_option_elim
                             (poly_add (integer_mod_ring p)
                                (poly_const (integer_mod_ring p)
                                   (ring_of_int (integer_mod_ring p) x))
                                (poly_var (integer_mod_ring p) NONE))
                             (\u. poly_var (integer_mod_ring p) (SOME u)))
                          (path v) =
                        poly_extend (integer_mod_ring p,
                          poly_ring (integer_mod_ring p)
                                    (:((num#num)#num)option))
                          (poly_const (integer_mod_ring p)) change
                          (abc_decoder_normal_form_coords
                              (abc_decoder_normal_form_n p s (poly_ring
                              (integer_mod_ring p) (:(num#num)#num))
                              (group_mul(abc_decoder_g s (abc_witt_w p s
                              (poly_ring (integer_mod_ring p)
                              (:(num#num)#num))))
                              (oai_linear_algebra_unitriangular_map
                              (ring_of_int (abc_witt_w p s (poly_ring
                              (integer_mod_ring p) (:(num#num)#num)))) (s + 1)
                              (group_mul(abc_decoder_g s integer_ring) g
                              (abc_decoder_simple integer_ring s i x)))
                              (abc_decoder_normal_form_cell p s (poly_ring
                              (integer_mod_ring p) (:(num#num)#num)) (poly_var
                              (integer_mod_ring p))))) v)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (integer_mod_ring p)
      (:((num#num)#num)option)`] ABC_WITT_W_TEICH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `rho = poly_extend (integer_mod_ring p,poly_ring (integer_mod_ring p)
       (:((num#num)#num)option)) (poly_const (integer_mod_ring p)) (\v. if v IN
       NONE INSERT IMAGE SOME (abc_decoder_slot s) then poly_var
       (integer_mod_ring p) v else poly_0 (integer_mod_ring p))` THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option),poly_ring (integer_mod_ring p)
       (:((num#num)#num)option)) rho /\ rho o abc_witt_w_teich (poly_ring
       (integer_mod_ring p) (:((num#num)#num)option)) s (poly_var
       (integer_mod_ring p) NONE) = abc_witt_w_teich (poly_ring
       (integer_mod_ring p) (:((num#num)#num)option)) s (poly_var
       (integer_mod_ring p) NONE)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN
    ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_RHO_HOM;
      ABC_DECODER_ORBIT_PROOF_RHO_TEICH; POLY_VAR; IN_INSERT];
    ALL_TAC] THEN
  ABBREV_TAC
   `cl = abc_decoder_normal_form_cell p s (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option)) (\v. poly_var (integer_mod_ring p) (SOME v))`
       THEN
  POP_ASSUM(LABEL_TAC "cl") THEN
  SUBGOAL_THEN
   `cl IN group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring
       (integer_mod_ring p) (:((num#num)#num)option)))) /\
       oai_linear_algebra_unitriangular_map (\w. rho o w) (s + 1) cl = cl /\
       abc_decoder_normal_form_has_degree p s (integer_mod_ring p)
       (abc_decoder_option_elim (&1) (abc_decoder_carnot p)) cl /\
       abc_decoder_normal_form_is_small p s (integer_mod_ring p)
       (abc_decoder_option_elim (&1) (abc_decoder_small_wt p)) cl`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cl"; "rho"] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_CELL_IN; POLY_VAR_UNIV];
      MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_RHO_CELL THEN
      ASM_REWRITE_TAC[POLY_VAR; IN_INSERT; IN_IMAGE] THEN MESON_TAC[];
      MATCH_MP_TAC ABC_DECODER_NORMAL_FORM_HAS_DEGREE_CELL THEN
      SIMP_TAC[ABC_WITT_DEG_X; abc_decoder_option_elim; REAL_LE_REFL];
      MATCH_MP_TAC ABC_DECODER_NORMAL_FORM_IS_SMALL_CELL THEN
      SIMP_TAC[ABC_WITT_LOW_X; abc_decoder_option_elim; REAL_LE_REFL]];
    ALL_TAC] THEN
  ABBREV_TAC
   `zt = ring_add (abc_witt_w p s (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option))) (ring_of_int (abc_witt_w p s (poly_ring
       (integer_mod_ring p) (:((num#num)#num)option))) t) (abc_witt_w_teich
       (poly_ring (integer_mod_ring p) (:((num#num)#num)option)) s (ring_sub
       (poly_ring (integer_mod_ring p) (:((num#num)#num)option)) (poly_var
       (integer_mod_ring p) NONE) (poly_const (integer_mod_ring p) (ring_of_int
       (integer_mod_ring p) t))))` THEN
  POP_ASSUM(LABEL_TAC "zt") THEN
  SUBGOAL_THEN
   `(zt IN ring_carrier(abc_witt_w p s (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option))) /\ rho o zt = zt) /\ abc_witt_w_deg p s
       (integer_mod_ring p) (abc_decoder_option_elim (&1) (abc_decoder_carnot
       p)) (&1) zt`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["zt"; "rho"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_RHO_Z THEN
     ASM_SMT_TAC[POLY_RING_CLAUSES; RING_SUB; POLY_VAR; POLY_CONST;
       RING_OF_INT];
      ASM_SMT_TAC[ABC_WITT_W_DEG_ADD; RING_OF_INT; RING_SUB; POLY_VAR_UNIV;
        POLY_CONST; ABC_DECODER_ORBIT_PROOF_DEG_INT; ABC_WITT_W_DEG_TEICH;
        POLY_RING_CLAUSES; ABC_WITT_DEG_SUB; ABC_WITT_DEG_X; ABC_WITT_DEG_C;
        abc_decoder_option_elim]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\v:(num#num)#num. abc_decoder_normal_form_coords (abc_decoder_normal_form_n
       p s (poly_ring (integer_mod_ring p) (:((num#num)#num)option))
       (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring (integer_mod_ring
       p) (:((num#num)#num)option)))) (group_mul(abc_decoder_g s (abc_witt_w p s
       (poly_ring (integer_mod_ring p) (:((num#num)#num)option))))
       (oai_linear_algebra_unitriangular_map (ring_of_int (abc_witt_w p s
       (poly_ring (integer_mod_ring p) (:((num#num)#num)option)))) (s + 1) g)
       (abc_decoder_simple (abc_witt_w p s (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option))) s i zt)) cl)) v` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option)))) (oai_linear_algebra_unitriangular_map
       (ring_of_int (abc_witt_w p s (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option)))) (s + 1) g) (abc_decoder_simple (abc_witt_w p
       s (poly_ring (integer_mod_ring p) (:((num#num)#num)option))) s i zt) IN
       group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring
       (integer_mod_ring p) (:((num#num)#num)option))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; ABC_DECODER_ORBIT_PROOF_LIFT_IN;
       ABC_DECODER_SIMPLE_IN];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `v:(num#num)#num` THEN DISCH_TAC THEN
    USE_THEN "cl" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_COORDS_SUBRING THEN
    ASM_SIMP_TAC(map (ISPECL [`p:num`; `s:num`; `poly_ring (integer_mod_ring p)
        (:((num#num)#num)option)`; `poly_ring (integer_mod_ring p)
        (:((num#num)#num)option)`]) [ABC_DECODER_ORBIT_PROOF_MAP_PROD;
        ABC_DECODER_ORBIT_PROOF_MAP_LIFT; ABC_DECODER_ORBIT_PROOF_MAP_SIMPLE_W]
        @ [ABC_DECODER_ORBIT_PROOF_LIFT_IN; ABC_DECODER_SIMPLE_IN; POLY_VAR;
        IN_INSERT; IN_IMAGE]) THEN
    MESON_TAC[];
    X_GEN_TAC `v:(num#num)#num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ABC_DECODER_NORMAL_FORM_HAS_DEGREE_ON_SLOT THEN
    EXISTS_TAC `s:num` THEN
    ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_HAS_DEGREE_NORMAL; GROUP_MUL;
      ABC_DECODER_NORMAL_FORM_HAS_DEGREE_MUL; ABC_DECODER_ORBIT_PROOF_LIFT_IN;
      ABC_DECODER_SIMPLE_IN; ABC_DECODER_ORBIT_PROOF_HAS_DEGREE_LIFT;
      ABC_DECODER_NORMAL_FORM_HAS_DEGREE_SIMPLE];
    X_GEN_TAC `v:(num#num)#num` THEN DISCH_TAC THEN
    ABBREV_TAC
     `et = poly_extend (integer_mod_ring p,poly_ring (integer_mod_ring p)
         (:(num#num)#num)) (poly_const (integer_mod_ring p))
         (abc_decoder_option_elim (poly_const (integer_mod_ring p) (ring_of_int
         (integer_mod_ring p) t)) (poly_var (integer_mod_ring p)))` THEN
    SUBGOAL_THEN
     `ring_homomorphism (poly_ring (integer_mod_ring p)
         (:((num#num)#num)option),poly_ring (integer_mod_ring p)
         (:(num#num)#num)) et /\ (!c. c IN ring_carrier(integer_mod_ring p) ==>
         et (poly_const (integer_mod_ring p) c) = poly_const (integer_mod_ring
         p) c) /\ et (poly_var (integer_mod_ring p) NONE) = poly_const
         (integer_mod_ring p) (ring_of_int (integer_mod_ring p) t) /\ (!v. et
         (poly_var (integer_mod_ring p) (SOME v)) = poly_var (integer_mod_ring
         p) v)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "et" THEN
      SIMP_TAC[ABC_DECODER_ORBIT_PROOF_EVAL_HOM;
          ABC_DECODER_ORBIT_PROOF_EVAL_VAR; POLY_CONST; RING_OF_INT;
          POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`p:num`; `s:num`; `integer_mod_ring p`;
         `et:((((num#num)#num)option->num)->int)->((num#num)#num->num)->int`;
         `\v:(num#num)#num. poly_var (integer_mod_ring p) (SOME v)`; `poly_var
         (integer_mod_ring p):(num#num)#num->((num#num)#num->num)->int`;
         `zt:num->(((num#num)#num)option->num)->int`; `g:num->num->int`;
         `i:num`; `v:(num#num)#num`]
     ABC_DECODER_ORBIT_PROOF_LINE_EVAL) THEN
    ASM_SMT_TAC[ABC_DECODER_ORBIT_PROOF_Z_EVAL; POLY_VAR_UNIV; RING_SUB_REFL;
      POLY_CONST; RING_OF_INT; RING_ADD_RZERO; ABC_WITT_W_TEICH;
      ABC_DECODER_ORBIT_PROOF_LIFT_MUL; ABC_DECODER_SIMPLE_IN; INTEGER_RING;
      ABC_DECODER_ORBIT_PROOF_LIFT_SIMPLE];
    ALL_TAC] THEN
  X_GEN_TAC `x:int` THEN
  ABBREV_TAC
   `zx = ring_add (abc_witt_w p s (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option))) (ring_of_int (abc_witt_w p s (poly_ring
       (integer_mod_ring p) (:((num#num)#num)option))) t) (abc_witt_w_teich
       (poly_ring (integer_mod_ring p) (:((num#num)#num)option)) s (ring_sub
       (poly_ring (integer_mod_ring p) (:((num#num)#num)option)) (poly_add
       (integer_mod_ring p) (poly_const (integer_mod_ring p) (ring_of_int
       (integer_mod_ring p) x)) (poly_var (integer_mod_ring p) NONE))
       (poly_const (integer_mod_ring p) (ring_of_int (integer_mod_ring p) t))))`
       THEN
  POP_ASSUM(LABEL_TAC "zx") THEN
  SUBGOAL_THEN
   `(zx:num->(((num#num)#num)option->num)->int) 0 =
    ring_add (poly_ring (integer_mod_ring p) (:((num#num)#num)option))
       (ring_of_int (poly_ring (integer_mod_ring p) (:((num#num)#num)option)) x)
       (abc_witt_w_teich (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option)) s (poly_var (integer_mod_ring p) NONE) 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB; ABC_DECODER_ORBIT_PROOF_POLY_ADD_IN; POLY_VAR_UNIV;
     RING_OF_INT; ABC_WITT_W_BASE; RING_HOMOMORPHISM_ADD;
     RING_HOMOMORPHISM_RING_OF_INT; abc_witt_w_teich;
     RING_HOMOMORPHISM_POLY_CONST; POLY_RING_CLAUSES;
     ABC_DECODER_ORBIT_PROOF_RING_ADD_SUB_CANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `zx IN ring_carrier(abc_witt_w p s (poly_ring (integer_mod_ring
      p) (:((num#num)#num)option))) /\ rho o zx = zx`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["zx"; "rho"] THEN
    MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_RHO_Z THEN
    ASM_SMT_TAC[POLY_RING_CLAUSES; RING_SUB;
      ABC_DECODER_ORBIT_PROOF_POLY_ADD_IN; POLY_VAR; POLY_CONST; RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `abc_decoder_option_elim (&1) (abc_decoder_small_wt p)`;
       `g:num->num->int`; `i:num`; `x:int`;
       `cl:num->num->num->(((num#num)#num)option->num)->int`; `abc_witt_w_teich
       (poly_ring (integer_mod_ring p) (:((num#num)#num)option)) s (poly_var
       (integer_mod_ring p) NONE)`; `zx:num->(((num#num)#num)option->num)->int`]
   ABC_DECODER_ORBIT_PROOF_CHANGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[POLY_VAR_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC option_INDUCT THEN
      SIMP_TAC[abc_decoder_option_elim; abc_decoder_small_wt; REAL_POS;
        REAL_POW_LE];
      MATCH_MP_TAC ABC_WITT_W_LOW_TEICH THEN MATCH_MP_TAC ABC_WITT_LOW_X THEN
      REWRITE_TAC[abc_decoder_option_elim; REAL_LE_REFL]];
    ALL_TAC] THEN
  ABBREV_TAC
   `cc = ring_sub (abc_witt_w p s (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option))) zx (ring_add (abc_witt_w p s (poly_ring
       (integer_mod_ring p) (:((num#num)#num)option))) (ring_of_int (abc_witt_w
       p s (poly_ring (integer_mod_ring p) (:((num#num)#num)option))) x)
       (abc_witt_w_teich (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option)) s (poly_var (integer_mod_ring p) NONE)))` THEN
  ABBREV_TAC `hh = abc_decoder_simple (abc_witt_w p s (poly_ring
      (integer_mod_ring p) (:((num#num)#num)option))) s i cc` THEN
  SUBGOAL_THEN `hh IN group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring
      (integer_mod_ring p) (:((num#num)#num)option))))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_SIMPLE_IN; RING_SUB; RING_ADD; RING_OF_INT;
      POLY_VAR_UNIV];
    ALL_TAC] THEN
  ABBREV_TAC
   `dl = group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring (integer_mod_ring
       p) (:((num#num)#num)option)))) (abc_decoder_simple (abc_witt_w p s
       (poly_ring (integer_mod_ring p) (:((num#num)#num)option))) s i
       (abc_witt_w_teich (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option)) s (poly_var (integer_mod_ring p) NONE)))
       (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring (integer_mod_ring
       p) (:((num#num)#num)option)))) (group_mul(abc_decoder_g s (abc_witt_w p s
       (poly_ring (integer_mod_ring p) (:((num#num)#num)option)))) hh cl)
       (group_inv(abc_decoder_g s (abc_witt_w p s (poly_ring (integer_mod_ring
       p) (:((num#num)#num)option)))) hh))` THEN
  SUBGOAL_THEN
   `dl IN group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring
       (integer_mod_ring p) (:((num#num)#num)option)))) /\
       oai_linear_algebra_unitriangular_map (\w. rho o w) (s + 1) dl = dl`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dl" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; ABC_DECODER_SIMPLE_IN; POLY_VAR_UNIV];
      MAP_EVERY EXPAND_TAC ["hh"; "cc"] THEN
      ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_DELTA_FIX; RING_OF_INT;
        POLY_VAR_UNIV; ABC_DECODER_ORBIT_PROOF_W_MAP_INT]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "low") (LABEL_TAC "eq")) THEN
  EXISTS_TAC
   `\v:(num#num)#num. abc_decoder_normal_form_coords (abc_decoder_normal_form_n
       p s (poly_ring (integer_mod_ring p) (:((num#num)#num)option)) dl) v` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_DECODER_ORBIT_PROOF_COORDS_SUBRING2];
    USE_THEN "low" ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `v:(num#num)#num` THEN DISCH_TAC THEN
  ABBREV_TAC
   `ex = poly_extend (integer_mod_ring p,poly_ring (integer_mod_ring p)
       (:((num#num)#num)option)) (poly_const (integer_mod_ring p))
       (abc_decoder_option_elim (poly_add (integer_mod_ring p) (poly_const
       (integer_mod_ring p) (ring_of_int (integer_mod_ring p) x)) (poly_var
       (integer_mod_ring p) NONE)) (\u. poly_var (integer_mod_ring p) (SOME
       u)))` THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (integer_mod_ring p)
       (:((num#num)#num)option),poly_ring (integer_mod_ring p)
       (:((num#num)#num)option)) ex /\ (!c. c IN ring_carrier(integer_mod_ring
       p) ==> ex (poly_const (integer_mod_ring p) c) = poly_const
       (integer_mod_ring p) c) /\ ex (poly_var (integer_mod_ring p) NONE) =
       poly_add (integer_mod_ring p) (poly_const (integer_mod_ring p)
       (ring_of_int (integer_mod_ring p) x)) (poly_var (integer_mod_ring p)
       NONE) /\ (!v:(num#num)#num. ex (poly_var (integer_mod_ring p) (SOME v)) =
       poly_var (integer_mod_ring p) (SOME v))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ex" THEN
    SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
        abc_decoder_option_elim; POLY_VAR_UNIV;
        ABC_DECODER_ORBIT_PROOF_POLY_ADD_IN; POLY_CONST; RING_OF_INT] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; IN_UNIV] THEN
    MATCH_MP_TAC option_INDUCT THEN
    SIMP_TAC[abc_decoder_option_elim; POLY_VAR_UNIV;
        ABC_DECODER_ORBIT_PROOF_POLY_ADD_IN; POLY_CONST; RING_OF_INT];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_ORBIT_PROOF_LINE_EVAL; POLY_VAR_UNIV;
    ABC_DECODER_ORBIT_PROOF_Z_EVAL]);;

(* ------------------------------------------------------------------------- *)
(* The orbit interface.                                                      *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_STATEMENT = prove
 (`!p s. prime p /\ ~(p = 2) /\ ~(s = 0)
         ==> ?point. abc_decoder_orbit p s point`,
  (REPEAT STRIP_TAC THEN
  EXISTS_TAC `(\g:num->num->int. \v:(num#num)#num.
      abc_decoder_normal_form_coords (abc_decoder_normal_form_n p s (poly_ring
      (integer_mod_ring p) (:(num#num)#num)) (group_mul(abc_decoder_g s
      (abc_witt_w p s (poly_ring (integer_mod_ring p) (:(num#num)#num))))
      (oai_linear_algebra_unitriangular_map (ring_of_int (abc_witt_w p s
      (poly_ring (integer_mod_ring p) (:(num#num)#num)))) (s + 1) g)
      (abc_decoder_normal_form_cell p s (poly_ring (integer_mod_ring p)
      (:(num#num)#num)) (poly_var (integer_mod_ring p))))) v)` THEN
  ASM_REWRITE_TAC[abc_decoder_orbit] THEN
  REPEAT CONJ_TAC) THENL
  [(REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_TRANS_SUBRING
      THEN
  ASM_SIMP_TAC[POLY_VAR]);
   (REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_DECODER_NORMAL_FORM_HAS_DEGREE_ON_SLOT THEN
  EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_TRANS_HAS_DEGREE THEN
      ASM_REWRITE_TAC[POLY_VAR_UNIV] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_DEG_X THEN
  REWRITE_TAC[REAL_LE_REFL]);
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_TRI THEN
       ASM_REWRITE_TAC[]);
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_CENTER THEN
       ASM_REWRITE_TAC[]);
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_ORBIT_PROOF_LINE THEN
       ASM_REWRITE_TAC[])]);;
