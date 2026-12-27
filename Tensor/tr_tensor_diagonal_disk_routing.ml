(* ------------------------------------------------------------------------- *)
(* Routing boundary flows and a minor sparsity estimate: every connected     *)
(* port map routes arbitrary zero-sum flows on its fixed stubs in some       *)
(* boundary order, with exactly the corresponding area (merging the cyclic   *)
(* words at the vertices along a spanning tree), which gives the existence   *)
(* of open lifts; contracting the parts of a partition preserves a low-rank  *)
(* bound, and a random three-colouring argument (positive definite area on   *)
(* slots) bounds the length of the contracted lists, which gives the         *)
(* sparsity of limited maps.                                                 *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_disk.ml,               *)
(* Tensor/tr_tensor_diagonal_disk_basic.ml and                               *)
(* Tensor/tr_tensor_diagonal_disk_spec.ml):                                  *)
(* - The theorem TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ASSEMBLY_STEP states the   *)
(*   existence of open lifts itself, and                                     *)
(*   TR_TENSOR_DIAGONAL_SPARSE_GENUS_ASSEMBLY_STEP states the sparsity of    *)
(*   limited maps itself (no propositions name them). Behind the latter      *)
(*   stand its form for vertex sets of any type,                             *)
(*   TR_TENSOR_DIAGONAL_SPARSE_GENUS_ANY, which cites it, and the            *)
(*   consequence of that form for panels,                                    *)
(*   TR_TENSOR_DIAGONAL_MAP_PANEL_SPARSE. The routing of the flows has no    *)
(*   constant: TR_TENSOR_DIAGONAL_MAP_EXISTS_ROUTING is stated with its      *)
(*   consequence, the open lift of the routed boundary order. Flows are      *)
(*   real^2 valued (the plane is real^2).                                    *)
(* - The constants tr_tensor_diagonal_map_minor_skew,                        *)
(*   tr_tensor_diagonal_map_minor_balanced and                               *)
(*   tr_tensor_diagonal_map_minor_low_rank take the finite index set Ix;     *)
(*   in the last the linear map to k coordinates is a family of k linear     *)
(*   functionals on the arrays x (coefficients c m i j, as in                *)
(*   tr_tensor_diagonal_map_limited); the plane vector with the components   *)
(*   x and y is vector [x;y]. List sums of reals are ITLIST; a list          *)
(*   without repetitions is tr_tensor_diagonal_list_nodup.                   *)
(* - Explicit hypotheses: FINITE V, map validity, labels in Ix, lists of     *)
(*   members of Ix, s a subset of Ix.                                        *)
(* - Internal definitions: tr_tensor_diagonal_route_partial (the partial     *)
(*   mergers of the routing), tr_tensor_diagonal_minor_slots,                *)
(*   tr_tensor_diagonal_minor_rowx and tr_tensor_diagonal_minor_rowy (the    *)
(*   slots of a colouring and the two test flows of the length bound).       *)
(* Arithmetic priority: prioritize_num (real arithmetic is annotated).       *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 66 of the 67 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_spec.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Routing.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_ROUTE_NODUP_CONS = prove
 (`!(h:A) t. tr_tensor_diagonal_list_nodup (CONS h t) <=> ~MEM h t /\ tr_tensor_diagonal_list_nodup t`,
  REWRITE_TAC[tr_tensor_diagonal_list_nodup; PAIRWISE; GSYM ALL_MEM] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_ROUTE_NODUP_APPEND = prove
 (`!(l:A list) k. tr_tensor_diagonal_list_nodup (APPEND l k) <=>
     tr_tensor_diagonal_list_nodup l /\ tr_tensor_diagonal_list_nodup k /\ (!x. MEM x l ==> ~MEM x k)`,
  REWRITE_TAC[tr_tensor_diagonal_list_nodup; PAIRWISE_APPEND] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_ROUTE_SUM_CONS = prove
 (`!(h:A) t (x:A->real). ~MEM h t ==> sum (set_of_list (CONS h t)) x = x h + sum (set_of_list t) x`,
  SIMP_TAC[set_of_list; SUM_CLAUSES; FINITE_SET_OF_LIST; IN_SET_OF_LIST]);;

let TR_TENSOR_DIAGONAL_ROUTE_SUM_APPEND = prove
 (`!(l:A list) k (x:A->real). (!a. MEM a l ==> ~MEM a k)
     ==> sum (set_of_list (APPEND l k)) x = sum (set_of_list l) x + sum (set_of_list k) x`,
  ASM_SMT_TAC[SET_OF_LIST_APPEND; SUM_UNION; FINITE_SET_OF_LIST; DISJOINT; IN_SET_OF_LIST]);;

let TR_TENSOR_DIAGONAL_ROUTE_VEC2_ZERO = prove
 (`vector [&0; &0]:real^2 = vec 0`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT]);;

let TR_TENSOR_DIAGONAL_ROUTE_LIST_SUM_PAIR = prove
 (`!(x:A->real) y l. tr_tensor_diagonal_list_nodup l
     ==> tr_tensor_diagonal_map_list_sum (MAP (\d. vector [x d; y d]:real^2) l) =
         vector [sum (set_of_list l) x; sum (set_of_list l) y]`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_LIST_SUM_NODUP; CART_EQ; DIMINDEX_2;
    FORALL_2; VECTOR_2; VSUM_COMPONENT]);;

let TR_TENSOR_DIAGONAL_ROUTE_AREA_DROP = prove
 (`!(p:A) L (X:A->real) Y x y.
     tr_tensor_diagonal_list_nodup (CONS p L) /\
     sum (set_of_list (CONS p L)) X = &0 /\ sum (set_of_list (CONS p L)) Y = &0 /\
     (!a. MEM a L ==> X a = x a /\ Y a = y a)
     ==> tr_tensor_diagonal_map_area (MAP (\d. vector [X d; Y d]:real^2) (CONS p L)) =
         tr_tensor_diagonal_map_area (MAP (\d. vector [x d; y d]) L)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`X:A->real`; `Y:A->real`; `CONS (p:A) L`] TR_TENSOR_DIAGONAL_ROUTE_LIST_SUM_PAIR) THEN
  ASM_REWRITE_TAC[MAP; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; TR_TENSOR_DIAGONAL_ROUTE_VEC2_ZERO] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_CONS_CLOSED] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MAP_EQ THEN ASM_SIMP_TAC[GSYM ALL_MEM]);;

let TR_TENSOR_DIAGONAL_ROUTE_EXISTS_ASSIGN = prove
 (`!(l:A list) (u:(real^2)list).
     tr_tensor_diagonal_list_nodup l /\ LENGTH u = LENGTH l ==> ?f. MAP f l = u`,
  LIST_INDUCT_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; LENGTH; NOT_SUC];
    ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_ROUTE_NODUP_CONS] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t':(real^2)list`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:A->real^2`) THEN
  EXISTS_TAC `\b:A. if b = h then (h':real^2) else f b` THEN
  ASM_SMT_TAC[MAP; MAP_EQ; ALL_MEM]);;

let tr_tensor_diagonal_route_partial = new_definition
 `tr_tensor_diagonal_route_partial (V:A->bool) (G:A#num->A#num) s l (R:(A#num->real)->A#num->real) <=>
    s SUBSET V /\
    tr_tensor_diagonal_list_nodup l /\
    (!d. MEM d l ==> d IN tr_tensor_diagonal_dart V /\ FST d IN s) /\
    (!d. d IN tr_tensor_diagonal_dart V /\ FST d IN s /\ ~MEM d l ==> FST (G d) IN s /\ ~(G d = d)) /\
    (!x d. ~(FST d IN s) \/ MEM d l ==> R x d = x d) /\
    (!x d. d IN tr_tensor_diagonal_dart V /\ x (G d) = --(x d) ==> R x (G d) = --(R x d)) /\
    (!x. sum (set_of_list l) x = &0
         ==> !v. v IN s ==> sum tr_tensor_diagonal_port (\p. R x (v,p)) = &0) /\
    (!x y. sum (set_of_list l) x = &0 /\ sum (set_of_list l) y = &0
           ==> sum s (\v. tr_tensor_diagonal_map_vertex_area (\d. vector [R x d; R y d]:real^2) v) =
               tr_tensor_diagonal_map_area (MAP (\d. vector [x d; y d]:real^2) l)) /\
    (!x y a b. R (\d. a * x d + b * y d) = (\d. a * R x d + b * R y d)) /\
    (!x y. (!d. d IN tr_tensor_diagonal_dart V ==> x d = y d)
           ==> !d. d IN tr_tensor_diagonal_dart V ==> R x d = R y d)`;;

let TR_TENSOR_DIAGONAL_ROUTE_SUM_FOUR = prove
 (`!a b c d (f:A->real). ~(a = b) /\ ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d) /\ ~(c = d)
     ==> sum {a,b,c,d} f = f a + f b + f c + f d`,
  REPEAT STRIP_TAC THEN SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_ROUTE_SUM_PORT = prove
 (`!(f:num->real). sum tr_tensor_diagonal_port f = f 0 + f 1 + f 2 + f 3`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_DISK_EULER_PORT_SUM);;

let TR_TENSOR_DIAGONAL_ROUTE_SUM_VERTEX = prove
 (`!(v:A) (x:A#num->real). sum {(v,0),(v,1),(v,2),(v,3)} x = x (v,0) + x (v,1) + x (v,2) + x (v,3)`,
  SMT_TAC[TR_TENSOR_DIAGONAL_ROUTE_SUM_FOUR; PAIR_EQ]);;

let TR_TENSOR_DIAGONAL_ROUTE_SINGLETON = prove
 (`!(V:A->bool) G v. tr_tensor_diagonal_map V G /\ v IN V
     ==> tr_tensor_diagonal_route_partial V G {v} [(v,0);(v,1);(v,2);(v,3)] (\x. x)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_route_partial; SING_SUBSET; MEM; IN_SING;
    tr_tensor_diagonal_list_nodup; PAIRWISE; ALL; PAIR_EQ; ARITH_EQ] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN ARITH_TAC;
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
    SIMP_TAC[];
    ASM_SMT_TAC[set_of_list; TR_TENSOR_DIAGONAL_ROUTE_SUM_PORT;
      TR_TENSOR_DIAGONAL_ROUTE_SUM_VERTEX];
    REWRITE_TAC[SUM_SING; tr_tensor_diagonal_map_vertex_area; MAP]]);;

let TR_TENSOR_DIAGONAL_ROUTE_ROTATE = prove
 (`!(V:A->bool) G s l k R.
     tr_tensor_diagonal_route_partial V G s (APPEND l k) R
     ==> tr_tensor_diagonal_route_partial V G s (APPEND k l) R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_route_partial] THEN
  SUBGOAL_THEN `set_of_list (APPEND (k:(A#num)list) l) = set_of_list (APPEND l k)` SUBST1_TAC THENL
   [REWRITE_TAC[SET_OF_LIST_APPEND] THEN SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MEM_APPEND; TR_TENSOR_DIAGONAL_ROUTE_NODUP_APPEND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[]; ASM_SMT_TAC[]; ASM_SMT_TAC[]; ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_CYCLE;
    TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND; MAP_APPEND; TR_TENSOR_DIAGONAL_ROUTE_LIST_SUM_PAIR;
    TR_TENSOR_DIAGONAL_ROUTE_NODUP_APPEND; TR_TENSOR_DIAGONAL_ROUTE_VEC2_ZERO]);;

let TR_TENSOR_DIAGONAL_ROUTE_FRONT = prove
 (`!(V:A->bool) G s l R d.
     tr_tensor_diagonal_route_partial V G s l R /\ d IN tr_tensor_diagonal_dart V /\
     FST d IN s /\ ~(FST (G d) IN s)
     ==> ?k. tr_tensor_diagonal_route_partial V G s (CONS d k) R`,
  ASM_SMT_TAC[tr_tensor_diagonal_route_partial; MEM_APPEND_DECOMPOSE; APPEND;
    TR_TENSOR_DIAGONAL_ROUTE_ROTATE]);;

let TR_TENSOR_DIAGONAL_ROUTE_INSERT = prove
 (`!(V:A->bool) G s d l k R z.
     FINITE V /\ tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_route_partial V G s (CONS d l) R /\
     ~(FST (G d) IN s) /\
     tr_tensor_diagonal_route_partial V G {FST (G d)} (CONS (G d) k) (\x. x) /\
     (!x a. z x a = if a = d then --(sum (set_of_list l) x)
                    else if a = G d then sum (set_of_list l) x else x a)
     ==> tr_tensor_diagonal_route_partial V G (FST (G d) INSERT s) (APPEND l k)
           (\x. R ((z:(A#num->real)->A#num->real) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [fv; mp; hs; hout; he; zdef] ->
    (match (CONJUNCTS(PURE_REWRITE_RULE[tr_tensor_diagonal_route_partial] hs),
            CONJUNCTS(PURE_REWRITE_RULE[tr_tensor_diagonal_route_partial] he)) with
     ([hs1;hs2;hs3;hs4;hs5;hs6;hs7;hs8;hs9;hs10], [he1;he2;he3;he4;he5;he6;he7;he8;he9;he10]) ->
      ASSUME_TAC fv THEN ASSUME_TAC mp THEN ASSUME_TAC hout THEN ASSUME_TAC hs1 THEN
      SUBGOAL_THEN `FINITE (s:A->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `(d:A#num) IN tr_tensor_diagonal_dart V /\ FST d IN s` STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC hs3 THEN REWRITE_TAC[MEM]; ALL_TAC] THEN
      SUBGOAL_THEN `(G:A#num->A#num) d IN tr_tensor_diagonal_dart V /\ G (G d) = d` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[tr_tensor_diagonal_map]; ALL_TAC] THEN
      MP_TAC hs2 THEN MP_TAC he2 THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_ROUTE_NODUP_CONS] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `!a:A#num. MEM a l ==> a IN tr_tensor_diagonal_dart V /\ FST a IN s` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MP_TAC(SPEC `a:A#num` hs3) THEN ASM_SIMP_TAC[MEM];
        ALL_TAC] THEN
      SUBGOAL_THEN `!a:A#num. MEM a k ==> a IN tr_tensor_diagonal_dart V /\ FST a = FST ((G:A#num->A#num) d)`
        ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MP_TAC(SPEC `a:A#num` he3) THEN ASM_SIMP_TAC[MEM; IN_SING];
        ALL_TAC] THEN
      SUBGOAL_THEN `!a:A#num. MEM a l ==> ~MEM a k` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~MEM ((G:A#num->A#num) d) l /\ ~MEM (d:A#num) k` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(!x a. MEM a l ==> (z:(A#num->real)->A#num->real) x a = x a) /\
        (!x a. MEM a k ==> z x a = x a) /\
        (!x. z x d = --(sum (set_of_list (l:(A#num)list)) x)) /\
        (!x. z x ((G:A#num->A#num) d) = sum (set_of_list l) x) /\
        (!x a. ~(a = d) /\ ~(a = G d) ==> z x a = x a)` STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[zdef] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `!x. sum (set_of_list (CONS (d:A#num) l)) ((z:(A#num->real)->A#num->real) x) = &0`
        ASSUME_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_ROUTE_SUM_CONS; SUM_EQ; IN_SET_OF_LIST]; ALL_TAC] THEN
      SUBGOAL_THEN `!x a. MEM a k ==> R ((z:(A#num->real)->A#num->real) x) a = x a` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MP_TAC(SPECL [`(z:(A#num->real)->A#num->real) x`; `a:A#num`] hs5) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `!x. R ((z:(A#num->real)->A#num->real) x) ((G:A#num->A#num) d) = sum (set_of_list l) x`
        ASSUME_TAC THENL
       [GEN_TAC THEN MP_TAC(SPECL [`(z:(A#num->real)->A#num->real) x`; `(G:A#num->A#num) d`] hs5) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!x. sum (set_of_list (APPEND l k)) x = &0
            ==> sum (set_of_list (CONS ((G:A#num->A#num) d) k)) (R ((z:(A#num->real)->A#num->real) x)) = &0`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_ROUTE_SUM_CONS] THEN
        SUBGOAL_THEN `sum (set_of_list (k:(A#num)list)) (R ((z:(A#num->real)->A#num->real) x)) =
                      sum (set_of_list k) x` SUBST1_TAC THENL
         [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_SET_OF_LIST]; ALL_TAC] THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_ROUTE_SUM_APPEND];
        ALL_TAC] THEN
      REWRITE_TAC[tr_tensor_diagonal_route_partial] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
        ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_ROUTE_NODUP_APPEND];
        ASM_SMT_TAC[MEM_APPEND];
        X_GEN_TAC `a:A#num` THEN REWRITE_TAC[MEM_APPEND; IN_INSERT; DE_MORGAN_THM] THEN STRIP_TAC THENL
         [ASM_CASES_TAC `a:A#num = (G:A#num->A#num) d` THENL
           [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
          MP_TAC(SPEC `a:A#num` he4) THEN ASM_SIMP_TAC[MEM; IN_SING];
          ASM_CASES_TAC `a:A#num = d` THENL
           [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
          MP_TAC(SPEC `a:A#num` hs4) THEN ASM_SIMP_TAC[MEM]];
        MAP_EVERY X_GEN_TAC [`x:A#num->real`; `a:A#num`] THEN
        REWRITE_TAC[MEM_APPEND; IN_INSERT; DE_MORGAN_THM] THEN STRIP_TAC THENL
         [MP_TAC(SPECL [`(z:(A#num->real)->A#num->real) x`; `a:A#num`] hs5) THEN ASM_SMT_TAC[];
          MP_TAC(SPECL [`(z:(A#num->real)->A#num->real) x`; `a:A#num`] hs5) THEN ASM_SMT_TAC[MEM];
          ASM_SIMP_TAC[]];
        MAP_EVERY X_GEN_TAC [`x:A#num->real`; `a:A#num`] THEN STRIP_TAC THEN
        MATCH_MP_TAC hs6 THEN ASM_SMT_TAC[tr_tensor_diagonal_map];
        X_GEN_TAC `x:A#num->real` THEN DISCH_TAC THEN X_GEN_TAC `v:A` THEN REWRITE_TAC[IN_INSERT] THEN
        STRIP_TAC THENL
         [MP_TAC(SPEC `R ((z:(A#num->real)->A#num->real) x):A#num->real` he7) THEN ASM_SIMP_TAC[IN_SING];
          MP_TAC(SPEC `(z:(A#num->real)->A#num->real) x` hs7) THEN ASM_SIMP_TAC[]];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        ASM_SIMP_TAC[SUM_CLAUSES] THEN
        MP_TAC(SPECL [`(z:(A#num->real)->A#num->real) x`; `(z:(A#num->real)->A#num->real) y`] hs8) THEN
        MP_TAC(SPECL [`R ((z:(A#num->real)->A#num->real) x):A#num->real`;
                      `R ((z:(A#num->real)->A#num->real) y):A#num->real`] he8) THEN
        ASM_SIMP_TAC[SUM_SING] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`d:A#num`; `l:(A#num)list`; `(z:(A#num->real)->A#num->real) x`;
                       `(z:(A#num->real)->A#num->real) y`; `x:A#num->real`; `y:A#num->real`]
          TR_TENSOR_DIAGONAL_ROUTE_AREA_DROP) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_ROUTE_NODUP_CONS]; DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(ISPECL [`(G:A#num->A#num) d`; `k:(A#num)list`; `R ((z:(A#num->real)->A#num->real) x):A#num->real`;
                       `R ((z:(A#num->real)->A#num->real) y):A#num->real`; `x:A#num->real`; `y:A#num->real`]
          TR_TENSOR_DIAGONAL_ROUTE_AREA_DROP) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_ROUTE_NODUP_CONS]; DISCH_THEN SUBST1_TAC] THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_APPEND_CLOSED;
                    TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND; MAP_APPEND;
                    TR_TENSOR_DIAGONAL_ROUTE_LIST_SUM_PAIR;
                    TR_TENSOR_DIAGONAL_ROUTE_NODUP_APPEND; TR_TENSOR_DIAGONAL_ROUTE_VEC2_ZERO];
        REPEAT GEN_TAC THEN
        SUBGOAL_THEN `(z:(A#num->real)->A#num->real) (\d. a * x d + b * y d) = (\d. a * z x d + b * z y d)`
          SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; zdef] THEN ASM_SMT_TAC[SUM_ADD; SUM_LMUL; FINITE_SET_OF_LIST];
          REWRITE_TAC[hs9; ETA_AX]];
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC hs10 THEN REWRITE_TAC[zdef] THEN ASM_SMT_TAC[SUM_EQ; IN_SET_OF_LIST]]
     | _ -> failwith "route insert 2")
   | _ -> failwith "route insert 1"));;

let TR_TENSOR_DIAGONAL_ROUTE_UNIV = prove
 (`!(V:A->bool) G.
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_preconn V G
     ==> ?l R. tr_tensor_diagonal_route_partial V G V l R`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `V:A->bool = {}` THENL
   [EXISTS_TAC `[]:(A#num)list` THEN EXISTS_TAC `\x:A#num->real. x` THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_route_partial; EMPTY_SUBSET; tr_tensor_diagonal_list_nodup; PAIRWISE; MEM;
                    NOT_IN_EMPTY; TR_TENSOR_DIAGONAL_MAP_IN_DART; SUM_CLAUSES; MAP; TR_TENSOR_DIAGONAL_MAP_AREA_NIL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `v0:A` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN
   `?n. (?s l R. s SUBSET (V:A->bool) /\ v0 IN s /\ CARD s = n /\ tr_tensor_diagonal_route_partial V G s l R) /\
        !m. (?s l R. s SUBSET (V:A->bool) /\ v0 IN s /\ CARD s = m /\ tr_tensor_diagonal_route_partial V G s l R)
            ==> m <= n`
  MP_TAC THENL
   [MP_TAC(ISPEC `\n. ?s l R. s SUBSET (V:A->bool) /\ v0 IN s /\ CARD s = n /\
                             tr_tensor_diagonal_route_partial V G s l R` num_MAX) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_ROUTE_SINGLETON; CARD_SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s:A->bool` (X_CHOOSE_THEN `l:(A#num)list` (X_CHOOSE_THEN `R:(A#num->real)->A#num->real`
      STRIP_ASSUME_TAC))) ASSUME_TAC)) THEN
  SUBGOAL_THEN `s:A->bool = V` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET] THEN X_GEN_TAC `w:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`G:A#num->A#num`; `v0:A`; `w:A`; `\u:A. u IN s`]
      TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_map_preconn]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `FST ((G:A#num->A#num) (v,i)) IN s` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((v:A),(i:num)) IN tr_tensor_diagonal_dart V` ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]; ALL_TAC] THEN
    MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `s:A->bool`; `l:(A#num)list`;
                   `R:(A#num->real)->A#num->real`; `(v:A),(i:num)`] TR_TENSOR_DIAGONAL_ROUTE_FRONT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k1:(A#num)list`) THEN
    ABBREV_TAC `e = (G:A#num->A#num) (v,i)` THEN
    MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `{FST (e:A#num)}`; `[(FST (e:A#num),0);(FST e,1);(FST e,2);(FST e,3)]`;
                   `\x:A#num->real. x`; `e:A#num`] TR_TENSOR_DIAGONAL_ROUTE_FRONT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_ROUTE_SINGLETON; TR_TENSOR_DIAGONAL_MAP_IN_DART;
        tr_tensor_diagonal_map];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `k2:(A#num)list`) THEN
    MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `s:A->bool`; `(v:A),(i:num)`; `k1:(A#num)list`;
                   `k2:(A#num)list`; `R:(A#num->real)->A#num->real`;
                   `\(x:A#num->real) a. if a = (v:A),(i:num) then --(sum (set_of_list (k1:(A#num)list)) x)
                                       else if a = (G:A#num->A#num) (v,i) then sum (set_of_list k1) x else x a`]
      TR_TENSOR_DIAGONAL_ROUTE_INSERT) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `CARD (FST (e:A#num) INSERT s)`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map];
      ASM_SMT_TAC[FINITE_SUBSET; CARD_CLAUSES]];
    MAP_EVERY EXISTS_TAC [`l:(A#num)list`; `R:(A#num->real)->A#num->real`] THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_ROUTE_NODUP_FILTER = prove
 (`!(p:A->bool) l. tr_tensor_diagonal_list_nodup l ==> tr_tensor_diagonal_list_nodup (FILTER p l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SMT_TAC[FILTER; TR_TENSOR_DIAGONAL_ROUTE_NODUP_CONS;
    MEM_FILTER]);;

let TR_TENSOR_DIAGONAL_ROUTE_SUM_FILTER = prove
 (`!(p:A->bool) l (x:A->real).
     sum (set_of_list (FILTER p l)) x = sum (set_of_list l) (\d. if p d then x d else &0)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `set_of_list (FILTER (p:A->bool) l) = {d | d IN set_of_list l /\ p d}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SET_OF_LIST; MEM_FILTER; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[SUM_RESTRICT_SET]]);;

let TR_TENSOR_DIAGONAL_ROUTE_LIST_SUM_FILTER = prove
 (`!(f:A->real^N) p l.
     tr_tensor_diagonal_map_list_sum (MAP (\a. if p a then f a else vec 0) l) =
     tr_tensor_diagonal_map_list_sum (MAP f (FILTER p l))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; FILTER; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MAP; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; VECTOR_ADD_LID]);;

let TR_TENSOR_DIAGONAL_ROUTE_AREA_FILTER = prove
 (`!(f:A->real^2) p l.
     tr_tensor_diagonal_map_area (MAP (\a. if p a then f a else vec 0) l) =
     tr_tensor_diagonal_map_area (MAP f (FILTER p l))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; FILTER; TR_TENSOR_DIAGONAL_MAP_AREA_CONS] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_ROUTE_LIST_SUM_FILTER; MAP; TR_TENSOR_DIAGONAL_MAP_AREA_CONS;
    TR_TENSOR_DIAGONAL_MAP_ZERO_WEDGE]);;

let TR_TENSOR_DIAGONAL_ROUTE_LINEAR = prove
 (`!(V:A->bool) G p.
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_preconn V G /\
     (!d. d IN tr_tensor_diagonal_dart V /\ p d ==> G d = d)
     ==> ?l (R:(A#num->real)->A#num->real).
           tr_tensor_diagonal_list_nodup l /\
           (!d. MEM d l ==> d IN tr_tensor_diagonal_dart V) /\
           (!d. d IN tr_tensor_diagonal_dart V ==> (MEM d l <=> p d)) /\
           (!x d. MEM d l ==> R x d = x d) /\
           (!x. sum (set_of_list l) x = &0 ==> tr_tensor_diagonal_map_scalar_flow V G l (R x)) /\
           (!x y. sum (set_of_list l) x = &0 /\ sum (set_of_list l) y = &0
                  ==> tr_tensor_diagonal_map_total_area V (\d. vector [R x d; R y d]:real^2) =
                      tr_tensor_diagonal_map_area (MAP (\d. vector [x d; y d]:real^2) l)) /\
           (!x y a b. R (\d. a * x d + b * y d) = (\d. a * R x d + b * R y d)) /\
           (!x y. (!d. d IN tr_tensor_diagonal_dart V ==> x d = y d)
                  ==> !d. d IN tr_tensor_diagonal_dart V ==> R x d = R y d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_ROUTE_UNIV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:(A#num)list` (X_CHOOSE_THEN `R0:(A#num->real)->A#num->real`
    (fun th -> match CONJUNCTS(PURE_REWRITE_RULE[tr_tensor_diagonal_route_partial] th) with
     [h1;h2;h3;h4;h5;h6;h7;h8;h9;h10] ->
      SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart (V:A->bool) /\ (p:A#num->bool) d ==> MEM d l0`
        ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
        MP_TAC(SPEC `d:A#num` h4) THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
        ALL_TAC] THEN
      EXISTS_TAC `FILTER (p:A#num->bool) l0` THEN
      EXISTS_TAC `\x. (R0:(A#num->real)->A#num->real) (\d. if (p:A#num->bool) d then x d else &0)` THEN
      REWRITE_TAC[MEM_FILTER; TR_TENSOR_DIAGONAL_ROUTE_SUM_FILTER] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_ROUTE_NODUP_FILTER THEN ACCEPT_TAC h2;
        ASM_MESON_TAC[h3];
        ASM_MESON_TAC[];
        REPEAT STRIP_TAC THEN MP_TAC(SPECL [`\d. if (p:A#num->bool) d then (x:A#num->real) d else &0`; `d:A#num`] h5) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:A#num->real` THEN DISCH_TAC THEN
        REWRITE_TAC[tr_tensor_diagonal_map_scalar_flow] THEN CONJ_TAC THENL
         [MP_TAC(SPEC `\d. if (p:A#num->bool) d then (x:A#num->real) d else &0` h7) THEN
          ASM_SIMP_TAC[];
          X_GEN_TAC `d:A#num` THEN REWRITE_TAC[MEM_FILTER] THEN STRIP_TAC THEN
          SUBGOAL_THEN `~((p:A#num->bool) d) /\ ~p ((G:A#num->A#num) d)` STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[tr_tensor_diagonal_map]; ALL_TAC] THEN
          MATCH_MP_TAC h6 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        REWRITE_TAC[tr_tensor_diagonal_map_total_area] THEN
        MP_TAC(SPECL [`\d. if (p:A#num->bool) d then (x:A#num->real) d else &0`;
                      `\d. if (p:A#num->bool) d then (y:A#num->real) d else &0`] h8) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_ROUTE_AREA_FILTER] THEN AP_TERM_TAC THEN
        MATCH_MP_TAC MAP_EQ THEN ASM_SMT_TAC[ALL_MEM; TR_TENSOR_DIAGONAL_ROUTE_VEC2_ZERO];
        REPEAT GEN_TAC THEN
        SUBGOAL_THEN `(\d. if (p:A#num->bool) d then a * (x:A#num->real) d + b * y d else &0) =
                      (\d. a * (\d. if p d then x d else &0) d + b * (\d. if p d then y d else &0) d)`
          SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
          REWRITE_TAC[h9]];
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC h10 THEN ASM_SIMP_TAC[]]
     | _ -> failwith "route linear"))));;

let TR_TENSOR_DIAGONAL_MAP_EXISTS_ROUTING = prove
 (`!(V:A->bool) G p.
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_preconn V G /\
     (!d. d IN tr_tensor_diagonal_dart V /\ p d ==> G d = d)
     ==> ?l. tr_tensor_diagonal_list_nodup l /\
             (!d. MEM d l ==> d IN tr_tensor_diagonal_dart V) /\
             (!d. d IN tr_tensor_diagonal_dart V ==> (MEM d l <=> p d)) /\
             tr_tensor_diagonal_map_open_lift V G l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_ROUTE_LINEAR) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)list` (X_CHOOSE_THEN `R:(A#num->real)->A#num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `l:(A#num)list` THEN ASM_REWRITE_TAC[tr_tensor_diagonal_map_open_lift] THEN
  X_GEN_TAC `u:(real^2)list` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(A#num)list`; `u:(real^2)list`] TR_TENSOR_DIAGONAL_ROUTE_EXISTS_ASSIGN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:A#num->real^2` (SUBST_ALL_TAC o SYM)) THEN
  SUBGOAL_THEN `sum (set_of_list l) (\d. (f:A#num->real^2) d$1) = &0 /\
                sum (set_of_list l) (\d. (f:A#num->real^2) d$2) = &0` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_map_list_sum (MAP (f:A#num->real^2) l) = vec 0` THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_LIST_SUM_NODUP; CART_EQ; DIMINDEX_2; FORALL_2;
      VSUM_COMPONENT; VEC_COMPONENT];
    ALL_TAC] THEN
  EXISTS_TAC `\d. vector [(R:(A#num->real)->A#num->real) (\d. (f:A#num->real^2) d$1) d;
                          R (\d. f d$2) d]:real^2` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_FLOW_COMPONENTS; DIMINDEX_2; ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_2; ETA_AX];
    MATCH_MP_TAC MAP_EQ THEN ASM_SMT_TAC[ALL_MEM; VECTOR_EXPAND_2];
    FIRST_X_ASSUM(MP_TAC o SPECL [`\d. (f:A#num->real^2) d$1`; `\d. (f:A#num->real^2) d$2`] o
      check (fun th -> try fst(dest_const(fst(strip_comb(lhand(snd(dest_imp(snd(strip_forall(concl th)))))))))
                           = "tr_tensor_diagonal_map_total_area" with _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MAP_EQ THEN ASM_SMT_TAC[ALL_MEM; VECTOR_EXPAND_2]]);;

let TR_TENSOR_DIAGONAL_ROUTE_NODUP_EL_INJ = prove
 (`!(l:A list) i j. tr_tensor_diagonal_list_nodup l /\ i < LENGTH l /\ j < LENGTH l /\ EL i l = EL j l
                    ==> i = j`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; ARITH_RULE `~(i < 0)`;
    TR_TENSOR_DIAGONAL_ROUTE_NODUP_CONS] THEN
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> STRUCT_CASES_TAC (SPEC v num_CASES)) [`i:num`; `j:num`] THEN
  ASM_SMT_TAC[EL; MEM_EL]);;

let TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ASSEMBLY_STEP = prove
 (`!(V:num->bool) G S.
     FINITE V /\ tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_map_preconn V G /\
     (!d. d IN tr_tensor_diagonal_dart V /\ S d ==> G d = d)
     ==> ?k stub.
           (!i. i < k ==> stub i IN tr_tensor_diagonal_dart V) /\
           (!i j. i < k /\ j < k /\ stub i = stub j ==> i = j) /\
           (!d. d IN tr_tensor_diagonal_dart V
                ==> ((?i. i < k /\ stub i = d) <=> S d)) /\
           tr_tensor_diagonal_map_open_lift V G (list_of_seq stub k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MAP_EXISTS_ROUTING) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(num#num)list` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`LENGTH (l:(num#num)list)`; `\i. EL i (l:(num#num)list)`] THEN
  ASM_SMT_TAC[LIST_OF_SEQ_EQ_SELF; TR_TENSOR_DIAGONAL_ROUTE_NODUP_EL_INJ; MEM_EXISTS_EL]);;

(* ------------------------------------------------------------------------- *)
(* Contraction and the minor edge bound.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_map_minor_skew = new_definition
 `tr_tensor_diagonal_map_minor_skew (Ix:I->bool) (x:I->I->real) <=>
    !i j. i IN Ix /\ j IN Ix ==> x j i = --(x i j)`;;

let tr_tensor_diagonal_map_minor_balanced = new_definition
 `tr_tensor_diagonal_map_minor_balanced (Ix:I->bool) (l:I->(I)list) (x:I->I->real) <=>
    !i. i IN Ix ==> ITLIST (\j s. x i j + s) (l i) (&0) = &0`;;

let tr_tensor_diagonal_map_minor_low_rank = new_definition
 `tr_tensor_diagonal_map_minor_low_rank (Ix:I->bool) (l:I->(I)list) k <=>
    ?c:num->I->I->real.
      !x y. tr_tensor_diagonal_map_minor_skew Ix x /\ tr_tensor_diagonal_map_minor_skew Ix y /\
            tr_tensor_diagonal_map_minor_balanced Ix l x /\ tr_tensor_diagonal_map_minor_balanced Ix l y /\
            (!m. m < k ==> sum Ix (\i. sum Ix (\j. c m i j * x i j)) = &0)
            ==> sum Ix (\i. tr_tensor_diagonal_map_area (MAP (\j. vector [x i j; y i j]:real^2) (l i))) = &0`;;

(* Internal: coefficients of linear functionals, representative darts of     *)
(* the arcs, and the low rank of the contracted lists.                       *)

let TR_TENSOR_DIAGONAL_MINOR_COEFF = prove
 (`!(U:B->bool) (L:(B->real)->real).
     FINITE U /\
     (!x y a b. L (\u. a * x u + b * y u) = a * L x + b * L y) /\
     (!x y. (!u. u IN U ==> x u = y u) ==> L x = L y)
     ==> !x. L x = sum U (\u. L (\v. if v = u then &1 else &0) * x u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(L:(B->real)->real) (\v. &0) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!S. FINITE S ==> !x. (L:(B->real)->real) (\v. sum S (\u. x u * (if v = u then &1 else &0))) =
                         sum S (\u. L (\v. if v = u then &1 else &0) * x u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN SIMP_TAC[SUM_CLAUSES] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s0:B`; `S:B->bool`] THEN STRIP_TAC THEN X_GEN_TAC `x:B->real` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`\v:B. if v = s0 then &1 else &0`;
      `\v:B. sum S (\u. (x:B->real) u * (if v = u then &1 else &0))`; `(x:B->real) s0`; `&1`]) THEN
    REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:B->real` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `U:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o SPEC `x:B->real`) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
  REWRITE_TAC[COND_RAND; REAL_MUL_RID; REAL_MUL_RZERO] THEN
  ONCE_REWRITE_TAC[MESON[] `(if (w:B) = u then (x:B->real) u else &0) = (if u = w then x w else &0)`] THEN
  ASM_REWRITE_TAC[SUM_DELTA]);;

let TR_TENSOR_DIAGONAL_MINOR_ITLIST_SUM = prove
 (`!(f:A->real) l. tr_tensor_diagonal_list_nodup l ==> ITLIST (\j s. f j + s) l (&0) = sum (set_of_list l) f`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; set_of_list; SUM_CLAUSES; TR_TENSOR_DIAGONAL_ROUTE_NODUP_CONS] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SUM_CLAUSES; FINITE_SET_OF_LIST; IN_SET_OF_LIST]);;

let TR_TENSOR_DIAGONAL_MINOR_INDEX = prove
 (`!(s:B->bool). FINITE s ==> ?ix:B->num. !x y. x IN s /\ y IN s /\ ix x = ix y ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B->bool`; `{m:num | m < CARD(s:B->bool)}`] CARD_LE_INJ) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MINOR_REPS = prove
 (`!(V:A->bool) G (p:A->I) s.
     FINITE V /\ tr_tensor_diagonal_map V G
     ==> ?use:A#num->bool.
           (!d. use d ==> d IN tr_tensor_diagonal_dart V /\
                          (p (FST d),p (FST (G d))) IN tr_tensor_diagonal_map_arcs V G p s) /\
           (!d. use d ==> use (G d)) /\
           (!i j. (i,j) IN tr_tensor_diagonal_map_arcs V G p s
                  ==> ?d. use d /\ p (FST d) = i /\ p (FST (G d)) = j) /\
           (!d e. use d /\ use e /\ p (FST d) = p (FST e) /\ p (FST (G d)) = p (FST (G e)) ==> d = e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART) THEN
  DISCH_THEN(X_CHOOSE_TAC `ix:A#num->num` o MATCH_MP TR_TENSOR_DIAGONAL_MINOR_INDEX) THEN
  UNDISCH_TAC `tr_tensor_diagonal_map (V:A->bool) G` THEN REWRITE_TAC[tr_tensor_diagonal_map] THEN DISCH_TAC THEN
  ABBREV_TAC `cost = \d:A#num. MIN ((ix:A#num->num) d) (ix ((G:A#num->A#num) d))` THEN
  SUBGOAL_THEN `!d e:A#num. d IN tr_tensor_diagonal_dart V /\ e IN tr_tensor_diagonal_dart V /\
                            (cost:A#num->num) d = cost e
                            ==> e = d \/ e = (G:A#num->A#num) d` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
     can (find_term (fun t -> t = `ix:A#num->num`)) (concl th))) THEN
  EXISTS_TAC `\d:A#num. d IN tr_tensor_diagonal_dart V /\
       ((p:A->I) (FST d),p (FST ((G:A#num->A#num) d))) IN tr_tensor_diagonal_map_arcs V G p s /\
       !e. e IN tr_tensor_diagonal_dart V /\ p (FST e) = p (FST d) /\ p (FST (G e)) = p (FST (G d))
           ==> (cost:A#num->num) d <= cost e` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_ARCS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[TR_TENSOR_DIAGONAL_MAP_MEM_ARCS; FST; SND]) THEN STRIP_TAC THEN
    MP_TAC(ISPEC `\n. ?d:A#num. d IN tr_tensor_diagonal_dart V /\ (p:A->I) (FST d) = i /\
                               p (FST ((G:A#num->A#num) d)) = j /\ (cost:A#num->num) d = n` num_WOP) THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_ARCS]]);;

let TR_TENSOR_DIAGONAL_MINOR_ITLIST_MAP = prove
 (`!(f:I->real) (g:B->I) l. ITLIST (\j s. f j + s) (MAP g l) (&0) = ITLIST (\d s. f (g d) + s) l (&0)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; ITLIST]);;

let TR_TENSOR_DIAGONAL_MINOR_COEFF2 = prove
 (`!(Ix:I->bool) (Tf:(I->I->real)->real).
     FINITE Ix /\
     (!x y a b. Tf (\i j. a * x i j + b * y i j) = a * Tf x + b * Tf y) /\
     (!x y. (!i j. i IN Ix /\ j IN Ix ==> x i j = y i j) ==> Tf x = Tf y)
     ==> !x. Tf x = sum Ix (\i. sum Ix (\j. Tf (\a b. if a = i /\ b = j then &1 else &0) * x i j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(Ix:I->bool) CROSS (Ix:I->bool)`; `\z:I#I->real. (Tf:(I->I->real)->real) (\a b. z (a,b))`]
    TR_TENSOR_DIAGONAL_MINOR_COEFF) THEN
  ASM_SIMP_TAC[FINITE_CROSS] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_CROSS];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `x:I->I->real` THEN MP_TAC(SPEC `\z:I#I. (x:I->I->real) (FST z) (SND z)` th)) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SUM_SUM_PRODUCT; GSYM CROSS] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]);;

let TR_TENSOR_DIAGONAL_MINOR_CONTRACT_EDGE = prove
 (`!(V:A->bool) G (p:A->I) Ix (use:A#num->bool) (bl:I->(A#num)list)
    (RR:I->(A#num->real)->A#num->real) (X:A#num->real) d.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix) /\ (!d. use d ==> use (G d)) /\
     (!i d. d IN tr_tensor_diagonal_dart {v | v IN V /\ p v = i} ==> (MEM d (bl i) <=> use d)) /\
     (!i x d. MEM d (bl i) ==> RR i x d = x d) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_map_scalar_flow {v | v IN V /\ p v = i}
                        (tr_tensor_diagonal_map_induce G (\v. p v = i)) (bl i) (RR i X)) /\
     (use d ==> X (G d) = --(X d)) /\ d IN tr_tensor_diagonal_dart V
     ==> RR (p (FST (G d))) X (G d) = --(RR (p (FST d)) X d)`,
  SMT_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART;
          tr_tensor_diagonal_map_scalar_flow; TR_TENSOR_DIAGONAL_MAP_INDUCE_FLIP_OF_POS;
          TR_TENSOR_DIAGONAL_MAP_INDUCE_FLIP_OF_NEG]);;

let TR_TENSOR_DIAGONAL_MINOR_CONTRACT_LOWRANK = prove
 (`!(V:A->bool) G k (Ix:I->bool) (p:A->I) (use:A#num->bool) (bl:I->(A#num)list)
    (RR:I->(A#num->real)->A#num->real).
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_limited V G k /\
     FINITE Ix /\ (!v. v IN V ==> p v IN Ix) /\
     (!d. use d ==> use (G d)) /\
     (!i. tr_tensor_diagonal_list_nodup (bl i)) /\
     (!i d. MEM d (bl i) ==> d IN tr_tensor_diagonal_dart {v | v IN V /\ p v = i}) /\
     (!i d. d IN tr_tensor_diagonal_dart {v | v IN V /\ p v = i} ==> (MEM d (bl i) <=> use d)) /\
     (!i x d. MEM d (bl i) ==> RR i x d = x d) /\
     (!i x. sum (set_of_list (bl i)) x = &0
            ==> tr_tensor_diagonal_map_scalar_flow {v | v IN V /\ p v = i}
                  (tr_tensor_diagonal_map_induce G (\v. p v = i)) (bl i) (RR i x)) /\
     (!i x y. sum (set_of_list (bl i)) x = &0 /\ sum (set_of_list (bl i)) y = &0
              ==> tr_tensor_diagonal_map_total_area {v | v IN V /\ p v = i}
                    (\d. vector [RR i x d; RR i y d]:real^2) =
                  tr_tensor_diagonal_map_area (MAP (\d. vector [x d; y d]:real^2) (bl i))) /\
     (!i x y a b. RR i (\d. a * x d + b * y d) = (\d. a * RR i x d + b * RR i y d)) /\
     (!i x y. (!d. d IN tr_tensor_diagonal_dart {v | v IN V /\ p v = i} ==> x d = y d)
              ==> !d. d IN tr_tensor_diagonal_dart {v | v IN V /\ p v = i} ==> RR i x d = RR i y d)
     ==> tr_tensor_diagonal_map_minor_low_rank Ix (\i. MAP (\d. p (FST (G d))) (bl i)) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `c:num->A#num->real` o REWRITE_RULE[tr_tensor_diagonal_map_limited]) THEN
  SUBGOAL_THEN `!d:A#num. d IN tr_tensor_diagonal_dart V
                          ==> (G:A#num->A#num) d IN tr_tensor_diagonal_dart V /\ G (G d) = d` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map]; ALL_TAC] THEN
  ABBREV_TAC `lft = \(x:I->I->real) (d:A#num).
      (RR:I->(A#num->real)->A#num->real) ((p:A->I) (FST d)) (\e. x (p (FST e)) (p (FST ((G:A#num->A#num) e)))) d` THEN
  SUBGOAL_THEN `!x d. (lft:(I->I->real)->A#num->real) x d =
      (RR:I->(A#num->real)->A#num->real) ((p:A->I) (FST d)) (\e. x (p (FST e)) (p (FST ((G:A#num->A#num) e)))) d`
    ASSUME_TAC THENL [EXPAND_TAC "lft" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) && is_abs(lhand(concl th)))) THEN
  SUBGOAL_THEN
   `!(x:I->I->real) i. i IN Ix /\
       tr_tensor_diagonal_map_minor_balanced Ix
         (\i. MAP (\d. (p:A->I) (FST ((G:A#num->A#num) d))) ((bl:I->(A#num)list) i)) x
       ==> sum (set_of_list (bl i)) (\e. x (p (FST e)) (p (FST (G e)))) = &0`
   ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_minor_balanced] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MINOR_ITLIST_MAP;
      TR_TENSOR_DIAGONAL_MINOR_ITLIST_SUM] THEN
    ASM_SMT_TAC[SUM_EQ; IN_SET_OF_LIST; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:I->I->real. tr_tensor_diagonal_map_minor_skew Ix x /\
      tr_tensor_diagonal_map_minor_balanced Ix
        (\i. MAP (\d. (p:A->I) (FST ((G:A#num->A#num) d))) ((bl:I->(A#num)list) i)) x
      ==> tr_tensor_diagonal_map_scalar_flow V G [] ((lft:(I->I->real)->A#num->real) x)`
   ASSUME_TAC THENL
   [X_GEN_TAC `x:I->I->real` THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_map_scalar_flow; MEM] THEN CONJ_TAC THENL
     [X_GEN_TAC `v:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[tr_tensor_diagonal_map_scalar_flow];
      ALL_TAC] THEN
    X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_MINOR_CONTRACT_EDGE THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `Ix:I->bool`; `use:A#num->bool`; `bl:I->(A#num)list`] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_map_minor_skew; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:I->I->real) y.
      tr_tensor_diagonal_map_minor_balanced Ix
        (\i. MAP (\d. (p:A->I) (FST ((G:A#num->A#num) d))) ((bl:I->(A#num)list) i)) x /\
      tr_tensor_diagonal_map_minor_balanced Ix (\i. MAP (\d. p (FST (G d))) (bl i)) y
      ==> tr_tensor_diagonal_map_total_area V
            (\d. vector [(lft:(I->I->real)->A#num->real) x d; lft y d]:real^2) =
          sum Ix (\i. tr_tensor_diagonal_map_area
                        (MAP (\j. vector [x i j; y i j]:real^2) (MAP (\d. p (FST (G d))) (bl i))))`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_total_area] THEN
    MP_TAC(ISPECL [`p:A->I`;
      `\v. tr_tensor_diagonal_map_vertex_area (\d. vector [(lft:(I->I->real)->A#num->real) x d; lft y d]:real^2) v`;
      `V:A->bool`; `Ix:I->bool`] SUM_GROUP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `tr_tensor_diagonal_map_total_area {v | v IN V /\ (p:A->I) v = i}
        (\d. vector [(RR:I->(A#num->real)->A#num->real) i
                       (\e. (x:I->I->real) (p (FST e)) (p (FST ((G:A#num->A#num) e)))) d;
                     RR i (\e. (y:I->I->real) (p (FST e)) (p (FST (G e)))) d]:real^2)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_map_total_area; SUM_EQ; tr_tensor_diagonal_map_vertex_area];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
      [`i:I`; `\e:A#num. (x:I->I->real) ((p:A->I) (FST e)) (p (FST ((G:A#num->A#num) e)))`;
       `\e:A#num. (y:I->I->real) ((p:A->I) (FST e)) (p (FST ((G:A#num->A#num) e)))`] o
      check (fun th -> is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
                       can (find_term (fun t -> try fst(dest_const t) = "tr_tensor_diagonal_map_area"
                                                with _ -> false)) (concl th))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM MAP_o] THEN
    MATCH_MP_TAC MAP_EQ THEN ASM_SMT_TAC[ALL_MEM; o_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_map_minor_low_rank] THEN
  EXISTS_TAC `\m i j. sum (tr_tensor_diagonal_dart V) (\d. (c:num->A#num->real) m d *
        (lft:(I->I->real)->A#num->real) (\a b. if a = i /\ b = j then &1 else &0) d)` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:I->I->real`; `y:I->I->real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_FLOW_COMPONENTS; DIMINDEX_2;
      ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`] THEN
    GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[VECTOR_2; ETA_AX] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[VECTOR_2] THEN
  MP_TAC(ISPECL [`Ix:I->bool`;
    `\x. sum (tr_tensor_diagonal_dart V) (\d. (c:num->A#num->real) m d * (lft:(I->I->real)->A#num->real) x d)`]
    TR_TENSOR_DIAGONAL_MINOR_COEFF2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_LMUL; SUM_ADD; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART; SUM_EQ];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x1:I->I->real`; `y1:I->I->real`] THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
      [`(p:A->I) (FST (d:A#num))`;
       `\e:A#num. (x1:I->I->real) ((p:A->I) (FST e)) (p (FST ((G:A#num->A#num) e)))`;
       `\e:A#num. (y1:I->I->real) ((p:A->I) (FST e)) (p (FST ((G:A#num->A#num) e)))`] o
      check (fun th -> let c = snd(strip_forall(concl th)) in is_imp c && is_forall(rand c))) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_MAP_MINOR_CONTRACTION = prove
 (`!(V:A->bool) G k (Ix:I->bool) p s.
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_limited V G k /\
     FINITE Ix /\ (!v. v IN V ==> p v IN Ix) /\ tr_tensor_diagonal_map_part V G p /\ s SUBSET Ix
     ==> ?l. (!i. i IN Ix ==> tr_tensor_diagonal_list_nodup (l i)) /\
             (!i j. i IN Ix ==> (MEM j (l i) <=> (i,j) IN tr_tensor_diagonal_map_arcs V G p s)) /\
             tr_tensor_diagonal_map_minor_low_rank Ix l k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_MINOR_REPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `use:A#num->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. ?bl (R:(A#num->real)->A#num->real).
      tr_tensor_diagonal_list_nodup bl /\
      (!d. MEM d bl ==> d IN tr_tensor_diagonal_dart {v | v IN V /\ (p:A->I) v = i}) /\
      (!d. d IN tr_tensor_diagonal_dart {v | v IN V /\ p v = i} ==> (MEM d bl <=> use d)) /\
      (!x d. MEM d bl ==> R x d = x d) /\
      (!x. sum (set_of_list bl) x = &0
           ==> tr_tensor_diagonal_map_scalar_flow {v | v IN V /\ p v = i}
                 (tr_tensor_diagonal_map_induce (G:A#num->A#num) (\v. p v = i)) bl (R x)) /\
      (!x y. sum (set_of_list bl) x = &0 /\ sum (set_of_list bl) y = &0
             ==> tr_tensor_diagonal_map_total_area {v | v IN V /\ p v = i}
                   (\d. vector [R x d; R y d]:real^2) =
                 tr_tensor_diagonal_map_area (MAP (\d. vector [x d; y d]:real^2) bl)) /\
      (!x y a b. R (\d. a * x d + b * y d) = (\d. a * R x d + b * R y d)) /\
      (!x y. (!d. d IN tr_tensor_diagonal_dart {v | v IN V /\ p v = i} ==> x d = y d)
             ==> !d. d IN tr_tensor_diagonal_dart {v | v IN V /\ p v = i} ==> R x d = R y d)`
   MP_TAC THENL
   [X_GEN_TAC `i:I` THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_ROUTE_LINEAR THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_INDUCE THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[tr_tensor_diagonal_map_part];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_MAP_INDUCE_FLIP_OF_NEG;
        TR_TENSOR_DIAGONAL_MAP_MEM_ARCS]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `bl:I->(A#num)list` (X_CHOOSE_THEN `RR:I->(A#num->real)->A#num->real` MP_TAC)) THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `\i. MAP (\d. (p:A->I) (FST ((G:A#num->A#num) d))) ((bl:I->(A#num)list) i)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_list_nodup; PAIRWISE_MAP; PAIRWISE_IMPLIES;
      TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[MEM_MAP; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MINOR_CONTRACT_LOWRANK]]);;

(* Internal: a nonzero kernel vector, the slots of a three-colouring with    *)
(* their positive definite area, and the average over all colourings.        *)

let TR_TENSOR_DIAGONAL_MINOR_HOMOG = prove
 (`!E. FINITE E
       ==> !(U:B->bool) (a:C->B->real).
             FINITE U /\ CARD E < CARD U
             ==> ?t. (?u. u IN U /\ ~(t u = &0)) /\ (!e. e IN E ==> sum U (\u. a e u * t u) = &0)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CARD_CLAUSES; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?u:B. u IN U` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MEMBER_NOT_EMPTY; CARD_CLAUSES];
      EXISTS_TAC `\v:B. if v = u then &1 else &0` THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e0:C`; `E:C->bool`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `CARD ((e0:C) INSERT E) < CARD (U:B->bool)` THEN ASM_SIMP_TAC[CARD_CLAUSES] THEN DISCH_TAC THEN
  ASM_CASES_TAC `!u:B. u IN U ==> (a:C->B->real) e0 u = &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`U:B->bool`; `a:C->B->real`]) THEN
    ASM_SMT_TAC[SUM_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u0:B` STRIP_ASSUME_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(U:B->bool) DELETE u0`;
    `\e u. (a:C->B->real) e u - a e u0 * a e0 u / a e0 u0`]) THEN
  ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->real` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `u1:B` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC `\u:B. if u = u0 then --(sum ((U:B->bool) DELETE u0) (\u. (a:C->B->real) e0 u * t u)) / a e0 u0
                    else t u` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `u1:B` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:C. sum (U:B->bool) (\u. (a:C->B->real) e u *
            (if u = u0 then --(sum (U DELETE u0) (\u. a e0 u * t u)) / a e0 u0 else t u)) =
          a e u0 * (--(sum (U DELETE u0) (\u. a e0 u * t u)) / a e0 u0) +
          sum (U DELETE u0) (\u. a e u * t u)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`\u:B. (a:C->B->real) e u *
            (if u = u0 then --(sum (U DELETE u0) (\u. a e0 u * t u)) / a e0 u0 else t u)`;
                               `U:B->bool`; `u0:B`] SUM_DELETE) THEN
    ASM_SMT_TAC[SUM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `e:C` THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((a:C->B->real) e0 u0 = &0)` THEN CONV_TAC REAL_FIELD;
    FIRST_X_ASSUM(MP_TAC o SPEC `e:C`) THEN ASM_SIMP_TAC[REAL_SUB_RDISTRIB; SUM_SUB; FINITE_DELETE;
      REAL_FIELD `!x y z w:real. (x * y / z) * w = (x / z) * (y * w)`; SUM_LMUL] THEN
    UNDISCH_TAC `~((a:C->B->real) e0 u0 = &0)` THEN CONV_TAC REAL_FIELD]);;

let TR_TENSOR_DIAGONAL_MINOR_HOMOG_LIN = prove
 (`!(E:C->bool) (U:B->bool) (L:C->(B->real)->real).
     FINITE E /\ FINITE U /\ CARD E < CARD U /\
     (!e x y a b. e IN E ==> L e (\u. a * x u + b * y u) = a * L e x + b * L e y) /\
     (!e x y. e IN E /\ (!u. u IN U ==> x u = y u) ==> L e x = L e y)
     ==> ?t. (?u. u IN U /\ ~(t u = &0)) /\ (!e. e IN E ==> L e t = &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [fe; fu; cd; lin; loc] ->
    MP_TAC(MP (SPEC_ALL TR_TENSOR_DIAGONAL_MINOR_HOMOG) fe) THEN
    DISCH_THEN(MP_TAC o SPECL [`U:B->bool`; `\e u. (L:C->(B->real)->real) e (\v. if v = u then &1 else &0)`]) THEN
    REWRITE_TAC[fu; cd] THEN DISCH_THEN(X_CHOOSE_THEN `t:B->real` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `t:B->real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`U:B->bool`; `(L:C->(B->real)->real) e`] TR_TENSOR_DIAGONAL_MINOR_COEFF) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[fu] THEN CONJ_TAC THENL
       [REPEAT GEN_TAC THEN MATCH_MP_TAC lin THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC loc THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SPEC `t:B->real`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:C` o check (fun th -> is_forall(concl th))) THEN
    ASM_REWRITE_TAC[]
   | _ -> failwith "homog lin"));;

let TR_TENSOR_DIAGONAL_MINOR_LIST_SUM_COMPONENT = prove
 (`!(L:(real^2)list) i. tr_tensor_diagonal_map_list_sum L$i = ITLIST (\z s. z$i + s) L (&0)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; ITLIST; VEC_COMPONENT; VECTOR_ADD_COMPONENT]);;

let TR_TENSOR_DIAGONAL_MINOR_AREA_AXIS = prove
 (`!(L:(real^2)list) k. (k = 1 \/ k = 2) /\ ALL (\z. z$k = &0) L ==> tr_tensor_diagonal_map_area L = &0`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_NIL; TR_TENSOR_DIAGONAL_MAP_AREA_CONS; ALL] THEN
  GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC (CONJUNCT1 th) THEN STRIP_ASSUME_TAC (CONJUNCT2 th)) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_list_sum (t:(real^2)list)$k = &0` ASSUME_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_MINOR_LIST_SUM_COMPONENT] THEN
    UNDISCH_TAC `ALL (\z:real^2. z$k = &0) t` THEN SPEC_TAC(`t:(real^2)list`,`t:(real^2)list`) THEN
    LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ITLIST; ALL; REAL_ADD_LID];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_map_wedge]);;

let TR_TENSOR_DIAGONAL_MINOR_SLOTSET_SHIFT = prove
 (`!n. {q | 2 * q + 1 < n + 2} = 0 INSERT IMAGE SUC {q | 2 * q + 1 < n}`,
  ASM_SMT_TAC[IN_IMAGE; num_CASES]);;

let TR_TENSOR_DIAGONAL_MINOR_SLOTSET_FINITE = prove
 (`!n. FINITE {q | 2 * q + 1 < n}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{q:num | q < n}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MINOR_PAIRS_AREA = prove
 (`!n (L:(real^2)list) a.
     LENGTH L = n /\
     (!q. 2 * q + 1 < LENGTH L ==> EL (2 * q) L = vector [a q; &0] /\ EL (2 * q + 1) L = vector [&0; a q]) /\
     (!m. LENGTH L = m + 1 /\ EVEN m ==> EL m L = vec 0)
     ==> tr_tensor_diagonal_map_area L = sum {q | 2 * q + 1 < LENGTH L} (\q. a q pow 2) /\
         tr_tensor_diagonal_map_list_sum L =
         vector [sum {q | 2 * q + 1 < LENGTH L} a; sum {q | 2 * q + 1 < LENGTH L} a]`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `L:(real^2)list` list_CASES) THENL
   [REWRITE_TAC[LENGTH; ARITH_RULE `~(2 * q + 1 < 0)`; EMPTY_GSPEC; SUM_CLAUSES;
                TR_TENSOR_DIAGONAL_MAP_AREA_NIL; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES;
                TR_TENSOR_DIAGONAL_ROUTE_VEC2_ZERO];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `t:(real^2)list` list_CASES) THENL
   [REWRITE_TAC[LENGTH; ARITH_RULE `~(2 * q + 1 < SUC 0)`; EMPTY_GSPEC; SUM_CLAUSES] THEN
    ASM_SMT_TAC[EL; TR_TENSOR_DIAGONAL_MAP_AREA_CONS; TR_TENSOR_DIAGONAL_MAP_AREA_NIL;
      TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; TR_TENSOR_DIAGONAL_MAP_ZERO_WEDGE; VECTOR_ADD_LID;
      TR_TENSOR_DIAGONAL_ROUTE_VEC2_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[LENGTH] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `LENGTH (t':(real^2)list)` o check (fun th -> is_forall(concl th) &&
    is_imp(snd(dest_forall(concl th))) && is_forall(rand(snd(dest_forall(concl th)))))) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`t':(real^2)list`; `\q. (a:num->real) (SUC q)`]) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[EL; TL; EVEN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> t = `vector:(real)list->real^2`)) (concl th))) THEN
  SIMP_TAC[ARITH_RULE `2 * 0 + 1 < SUC (SUC n)`; ARITH_RULE `2 * 0 = 0`; ARITH_RULE `2 * 0 + 1 = 1`;
    SMT[EL; HD; TL; ONE] `!(h:real^2) h' t. EL 0 (CONS h t) = h /\ EL 1 (CONS h (CONS h' t)) = h'`;
    ARITH_RULE `SUC (SUC n) = n + 2`; TR_TENSOR_DIAGONAL_MINOR_SLOTSET_SHIFT; SUM_CLAUSES;
    FINITE_IMAGE; TR_TENSOR_DIAGONAL_MINOR_SLOTSET_FINITE; IN_IMAGE; NOT_SUC; SUM_IMAGE; SUC_INJ;
    MESON[o_DEF] `!(f:num->real) (g:num->num). f o g = \q. f (g q)`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_AREA_CONS; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_map_wedge; VECTOR_2; VECTOR_ADD_COMPONENT; CART_EQ; DIMINDEX_2]);;

let tr_tensor_diagonal_minor_slots = new_definition
 `tr_tensor_diagonal_minor_slots (c:I->num) (l:I->(I)list) i =
    {q | 2 * q + 1 < LENGTH (l i) /\ c i = 0 /\ c (EL (2 * q) (l i)) = 1 /\ c (EL (2 * q + 1) (l i)) = 2}`;;

let tr_tensor_diagonal_minor_rowx = new_definition
 `tr_tensor_diagonal_minor_rowx (c:I->num) (l:I->(I)list) (t:I#num->real) i j =
    sum (tr_tensor_diagonal_minor_slots c l i) (\q. if EL (2 * q) (l i) = j then t (i,q) else &0)`;;

let tr_tensor_diagonal_minor_rowy = new_definition
 `tr_tensor_diagonal_minor_rowy (c:I->num) (l:I->(I)list) (t:I#num->real) i j =
    sum (tr_tensor_diagonal_minor_slots c l i) (\q. if EL (2 * q + 1) (l i) = j then t (i,q) else &0)`;;

let TR_TENSOR_DIAGONAL_MINOR_SLOTS_FINITE = prove
 (`!(c:I->num) l i. FINITE (tr_tensor_diagonal_minor_slots c l i)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{q | 2 * q + 1 < LENGTH ((l:I->(I)list) i)}` THEN
  SIMP_TAC[TR_TENSOR_DIAGONAL_MINOR_SLOTSET_FINITE; tr_tensor_diagonal_minor_slots; SUBSET;
    IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_MINOR_SLOTS_EMPTY = prove
 (`!(c:I->num) l i. ~(c i = 0) ==> tr_tensor_diagonal_minor_slots c l i = {}`,
  SIMP_TAC[tr_tensor_diagonal_minor_slots; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]);;

let TR_TENSOR_DIAGONAL_MINOR_ROWX_EL = prove
 (`!(c:I->num) l t i p.
     tr_tensor_diagonal_list_nodup (l i) /\ p < LENGTH (l i)
     ==> tr_tensor_diagonal_minor_rowx c l t i (EL p (l i)) =
         sum (tr_tensor_diagonal_minor_slots c l i) (\q. if 2 * q = p then t (i,q) else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_minor_rowx] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `q:num` THEN
  REWRITE_TAC[tr_tensor_diagonal_minor_slots; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_ROUTE_NODUP_EL_INJ]);;

let TR_TENSOR_DIAGONAL_MINOR_ROWY_EL = prove
 (`!(c:I->num) l t i p.
     tr_tensor_diagonal_list_nodup (l i) /\ p < LENGTH (l i)
     ==> tr_tensor_diagonal_minor_rowy c l t i (EL p (l i)) =
         sum (tr_tensor_diagonal_minor_slots c l i) (\q. if 2 * q + 1 = p then t (i,q) else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_minor_rowy] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `q:num` THEN
  REWRITE_TAC[tr_tensor_diagonal_minor_slots; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_ROUTE_NODUP_EL_INJ]);;

let TR_TENSOR_DIAGONAL_MINOR_ROW_OTHER = prove
 (`!(c:I->num) l t i j.
     (~(c i = 1) ==> tr_tensor_diagonal_minor_rowx c l t j i = &0) /\
     (~(c i = 2) ==> tr_tensor_diagonal_minor_rowy c l t j i = &0)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_minor_rowx; tr_tensor_diagonal_minor_rowy] THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `q:num` THEN
  REWRITE_TAC[tr_tensor_diagonal_minor_slots; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_MINOR_PARITY = prove
 (`!q q'. ~(2 * q' = 2 * q + 1) /\ ~(2 * q' + 1 = 2 * q)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
  REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH]);;

let TR_TENSOR_DIAGONAL_MINOR_ROW_AREA = prove
 (`!(c:I->num) l t i.
     tr_tensor_diagonal_list_nodup (l i)
     ==> tr_tensor_diagonal_map_area
           (MAP (\j. vector [tr_tensor_diagonal_minor_rowx c l t i j - tr_tensor_diagonal_minor_rowx c l t j i;
                             tr_tensor_diagonal_minor_rowy c l t i j - tr_tensor_diagonal_minor_rowy c l t j i]:real^2)
                (l i)) =
         sum (tr_tensor_diagonal_minor_slots c l i) (\q. t (i,q) pow 2)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(c:I->num) i = 0` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MINOR_SLOTS_EMPTY; SUM_CLAUSES; tr_tensor_diagonal_minor_rowx;
      tr_tensor_diagonal_minor_rowy] THEN
    REWRITE_TAC[GSYM tr_tensor_diagonal_minor_rowx; GSYM tr_tensor_diagonal_minor_rowy; REAL_SUB_LZERO] THEN
    ASM_CASES_TAC `(c:I->num) i = 2` THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MINOR_AREA_AXIS THEN EXISTS_TAC `1` THEN
      ASM_SMT_TAC[ALL_MEM; MEM_MAP; VECTOR_2; TR_TENSOR_DIAGONAL_MINOR_ROW_OTHER];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_MINOR_AREA_AXIS THEN EXISTS_TAC `2` THEN
      ASM_SMT_TAC[ALL_MEM; MEM_MAP; VECTOR_2; TR_TENSOR_DIAGONAL_MINOR_ROW_OTHER]]] THEN
  MP_TAC(ISPECL [`LENGTH ((l:I->(I)list) i)`;
    `MAP (\j. vector [tr_tensor_diagonal_minor_rowx c l t i j - tr_tensor_diagonal_minor_rowx c l t j i;
                      tr_tensor_diagonal_minor_rowy c l t i j - tr_tensor_diagonal_minor_rowy (c:I->num) l t j i]:real^2)
          ((l:I->(I)list) i)`;
    `\q. if q IN tr_tensor_diagonal_minor_slots (c:I->num) l i then (t:I#num->real) (i,q) else &0`]
    TR_TENSOR_DIAGONAL_MINOR_PAIRS_AREA) THEN
  REWRITE_TAC[LENGTH_MAP] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[EL_MAP; ARITH_RULE `2 * q + 1 < n ==> 2 * q < n`; ARITH_RULE `n = m + 1 ==> m < n`;
      TR_TENSOR_DIAGONAL_MINOR_ROW_OTHER; ARITH_RULE `~(0 = 1)`; ARITH_RULE `~(0 = 2)`;
      REAL_SUB_RZERO; TR_TENSOR_DIAGONAL_MINOR_ROWX_EL; TR_TENSOR_DIAGONAL_MINOR_ROWY_EL] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      SIMP_TAC[ARITH_RULE `2 * q' = 2 * q <=> q' = q`; TR_TENSOR_DIAGONAL_MINOR_PARITY;
        ARITH_RULE `2 * q' + 1 = 2 * q + 1 <=> q' = q`; SUM_DELTA; SUM_0];
      X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_ROUTE_VEC2_ZERO] THEN AP_TERM_TAC THEN
      REWRITE_TAC[CONS_11] THEN CONJ_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
      REWRITE_TAC[tr_tensor_diagonal_minor_slots; IN_ELIM_THM] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq(concl th) && is_var(rand(concl th)) &&
        fst(dest_var(rand(concl th))) = "m")) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> try fst(dest_const(rator(concl th))) = "EVEN" with _ -> false)) THEN
      REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; REAL_POW_ZERO; ARITH_RULE `~(2 = 0)`;
    GSYM SUM_RESTRICT_SET] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; tr_tensor_diagonal_minor_slots] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MINOR_ROW_LINEAR = prove
 (`!(c:I->num) l t1 t2 a b i j.
     tr_tensor_diagonal_minor_rowx c l (\u. a * t1 u + b * t2 u) i j =
     a * tr_tensor_diagonal_minor_rowx c l t1 i j + b * tr_tensor_diagonal_minor_rowx c l t2 i j /\
     tr_tensor_diagonal_minor_rowy c l (\u. a * t1 u + b * t2 u) i j =
     a * tr_tensor_diagonal_minor_rowy c l t1 i j + b * tr_tensor_diagonal_minor_rowy c l t2 i j`,
  ASM_SMT_TAC[tr_tensor_diagonal_minor_rowx; tr_tensor_diagonal_minor_rowy; SUM_LMUL; SUM_ADD;
    TR_TENSOR_DIAGONAL_MINOR_SLOTS_FINITE; SUM_EQ]);;

let TR_TENSOR_DIAGONAL_MINOR_ROW_LOCAL = prove
 (`!(c:I->num) l t1 t2 i j.
     (!q. q IN tr_tensor_diagonal_minor_slots c l i ==> t1 (i,q) = t2 (i,q))
     ==> tr_tensor_diagonal_minor_rowx c l t1 i j = tr_tensor_diagonal_minor_rowx c l t2 i j /\
         tr_tensor_diagonal_minor_rowy c l t1 i j = tr_tensor_diagonal_minor_rowy c l t2 i j`,
  SMT_TAC[tr_tensor_diagonal_minor_rowx; tr_tensor_diagonal_minor_rowy; SUM_EQ]);;

let TR_TENSOR_DIAGONAL_MINOR_CARD_DEP = prove
 (`!(Ix:I->bool) (S:I->num->bool).
     FINITE Ix /\ (!i. FINITE (S i))
     ==> FINITE {p:I#num | FST p IN Ix /\ SND p IN S (FST p)} /\
         CARD {p:I#num | FST p IN Ix /\ SND p IN S (FST p)} = nsum Ix (\i. CARD (S i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {p:I#num | FST p IN Ix /\ SND p IN S (FST p)}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(Ix:I->bool) CROSS UNIONS (IMAGE (S:I->num->bool) Ix)` THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; IN_UNIONS; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(MATCH_MP CARD_EQ_NSUM (ASSUME `FINITE {p:I#num | FST p IN Ix /\ SND p IN S (FST p)}`)) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`FST:I#num->I`; `\p:I#num. 1`; `{p:I#num | FST p IN Ix /\ SND p IN S (FST p)}`;
                 `Ix:I->bool`] NSUM_GROUP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `{x | x IN {p:I#num | FST p IN Ix /\ SND p IN S (FST p)} /\ FST x = i} = IMAGE (\q. i,q) (S i)`
    SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
  ASM_SMT_TAC[CARD_EQ_NSUM; FINITE_IMAGE; CARD_IMAGE_INJ]);;

let TR_TENSOR_DIAGONAL_MINOR_SUMEVAL = prove
 (`(!a:I#num. ?z:I#num. (INL a:(I#num)+num) = INL z) /\ (!m:num. ~(?z:I#num. (INR m:(I#num)+num) = INL z))`,
  SMT_TAC[injectivity "sum"; distinctness "sum"]);;

let TR_TENSOR_DIAGONAL_MINOR_SLOT_BOUND = prove
 (`!(Ix:I->bool) s l k (c:I->num).
     FINITE Ix /\ s SUBSET Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_list_nodup (l i)) /\
     (!i j. i IN Ix /\ MEM j (l i) ==> j IN Ix) /\
     (!i. i IN Ix /\ ~(i IN s) ==> l i = []) /\
     tr_tensor_diagonal_map_minor_low_rank Ix l k
     ==> nsum Ix (\i. CARD (tr_tensor_diagonal_minor_slots c l i)) <= 2 * CARD s + k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `cc:num->I->I->real` o REWRITE_RULE[tr_tensor_diagonal_map_minor_low_rank]) THEN
  SUBGOAL_THEN `FINITE (s:I->bool)` ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ix:I->bool`; `tr_tensor_diagonal_minor_slots (c:I->num) l`] TR_TENSOR_DIAGONAL_MINOR_CARD_DEP) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MINOR_SLOTS_FINITE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ABBREV_TAC `U = {p:I#num | FST p IN Ix /\ SND p IN tr_tensor_diagonal_minor_slots (c:I->num) l (FST p)}` THEN
  ABBREV_TAC `E = IMAGE (\i:I. (INL (i,0):(I#num)+num)) s UNION IMAGE (\i. INL (i,1)) s UNION
                  IMAGE (INR:num->(I#num)+num) {m | m < k}` THEN
  SUBGOAL_THEN `FINITE (E:(I#num)+num->bool) /\ CARD E <= 2 * CARD (s:I->bool) + k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT; CARD_UNION_LE; CARD_IMAGE_LE;
     CARD_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`E:(I#num)+num->bool`; `U:I#num->bool`;
    `\e (t:I#num->real).
       if (?z:I#num. e = INL z)
       then (if SND (OUTL e) = 0
             then sum (set_of_list ((l:I->(I)list) (FST (OUTL e))))
                    (\j. tr_tensor_diagonal_minor_rowx (c:I->num) l t (FST (OUTL e)) j -
                         tr_tensor_diagonal_minor_rowx c l t j (FST (OUTL e)))
             else sum (set_of_list (l (FST (OUTL e))))
                    (\j. tr_tensor_diagonal_minor_rowy c l t (FST (OUTL e)) j -
                         tr_tensor_diagonal_minor_rowy c l t j (FST (OUTL e))))
       else sum (Ix:I->bool) (\i. sum Ix (\j. (cc:num->I->I->real) (OUTR e) i j *
                (tr_tensor_diagonal_minor_rowx c l t i j - tr_tensor_diagonal_minor_rowx c l t j i)))`]
    TR_TENSOR_DIAGONAL_MINOR_HOMOG_LIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`e:(I#num)+num`; `t1:I#num->real`; `t2:I#num->real`; `a:real`; `b:real`] THEN
      EXPAND_TAC "E" THEN REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MINOR_SUMEVAL; OUTL; OUTR; ARITH_RULE `~(1 = 0)`;
        TR_TENSOR_DIAGONAL_MINOR_ROW_LINEAR] THEN
      ASM_SMT_TAC[SUM_LMUL; SUM_ADD; FINITE_SET_OF_LIST; SUM_EQ];
      MAP_EVERY X_GEN_TAC [`e:(I#num)+num`; `t1:I#num->real`; `t2:I#num->real`] THEN
      EXPAND_TAC "E" THEN EXPAND_TAC "U" THEN REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      SUBGOAL_THEN `!i j. i IN (Ix:I->bool)
                          ==> tr_tensor_diagonal_minor_rowx (c:I->num) l t1 i j =
                              tr_tensor_diagonal_minor_rowx c l t2 i j /\
                              tr_tensor_diagonal_minor_rowy c l t1 i j = tr_tensor_diagonal_minor_rowy c l t2 i j`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MINOR_ROW_LOCAL];
        ALL_TAC] THEN
      ASM_SMT_TAC[OUTL; SUM_EQ; IN_SET_OF_LIST]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:I#num->real` (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u0:I#num` STRIP_ASSUME_TAC)
    ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\i j. tr_tensor_diagonal_minor_rowx (c:I->num) l (t:I#num->real) i j - tr_tensor_diagonal_minor_rowx c l t j i`;
    `\i j. tr_tensor_diagonal_minor_rowy (c:I->num) l (t:I#num->real) i j -
      tr_tensor_diagonal_minor_rowy c l t j i`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_minor_skew; tr_tensor_diagonal_map_minor_balanced] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MINOR_ITLIST_SUM] THEN
      ASM_CASES_TAC `(i:I) IN s` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `(INL ((i:I),0)):(I#num)+num`) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
        REWRITE_TAC[TR_TENSOR_DIAGONAL_MINOR_SUMEVAL; OUTL];
        ASM_SIMP_TAC[set_of_list; SUM_CLAUSES]];
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MINOR_ITLIST_SUM] THEN
      ASM_CASES_TAC `(i:I) IN s` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `(INL ((i:I),1)):(I#num)+num`) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
        REWRITE_TAC[TR_TENSOR_DIAGONAL_MINOR_SUMEVAL; OUTL; ARITH_RULE `~(1 = 0)`];
        ASM_SIMP_TAC[set_of_list; SUM_CLAUSES]];
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(INR m):(I#num)+num`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[IN_IMAGE];
                      ALL_TAC] THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_MINOR_SUMEVAL; OUTR]];
    BETA_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MINOR_ROW_AREA] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\i. sum (tr_tensor_diagonal_minor_slots (c:I->num) l i) (\q. (t:I#num->real) (i,q) pow 2)`;
                 `Ix:I->bool`] SUM_POS_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; REAL_LE_POW_2]; ALL_TAC] THEN
  UNDISCH_TAC `(u0:I#num) IN U` THEN EXPAND_TAC "U" THEN ASM_SMT_TAC[SUM_POS_EQ_0;
    TR_TENSOR_DIAGONAL_MINOR_SLOTS_FINITE; REAL_LE_POW_2; REAL_POW_EQ_0]);;

let TR_TENSOR_DIAGONAL_MINOR_SLOTSET_CARD = prove
 (`!n. n <= 2 * CARD {q | 2 * q + 1 < n} + 1`,
  GEN_TAC THEN MP_TAC(SPECL [`n:num`; `2`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC `m = n DIV 2` THEN ABBREV_TAC `r = n MOD 2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `{q | 2 * q + 1 < n} = {q | q < m}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[CARD_NUMSEG_LT] THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_MINOR_COLOR_COUNT = prove
 (`!(Ix:I->bool) C i a b.
     FINITE Ix /\
     C = {c:I->num | (!x. x IN Ix ==> c x IN {m | m < 3}) /\ (!x. ~(x IN Ix) ==> c x = 0)} /\
     i IN Ix /\ a IN Ix /\ b IN Ix /\ ~(i = a) /\ ~(i = b) /\ ~(a = b)
     ==> CARD C <= 27 * CARD {c | c IN C /\ c i = 0 /\ c a = 1 /\ c b = 2}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (C:(I->num)->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  ABBREV_TAC `G = {c:I->num | c IN C /\ c i = 0 /\ c a = 1 /\ c b = 2}` THEN
  SUBGOAL_THEN `FINITE (G:(I->num)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD ({m:num | m < 3} CROSS {m:num | m < 3} CROSS {m:num | m < 3} CROSS (G:(I->num)->bool))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SIMP_TAC[CARD_CROSS; FINITE_CROSS; FINITE_NUMSEG_LT; ASSUME `FINITE (G:(I->num)->bool)`; CARD_NUMSEG_LT] THEN
    ARITH_TAC] THEN
  SUBGOAL_THEN
   `CARD (C:(I->num)->bool) =
    CARD (IMAGE (\c:I->num. (c i,c a,c b,(\x. if x = i then 0 else if x = a then 1 else if x = b then 2 else c x))) C)`
   SUBST1_TAC THENL [ASM_SMT_TAC[CARD_IMAGE_INJ; FUN_EQ_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; ASSUME `FINITE (G:(I->num)->bool)`; SUBSET;
    FORALL_IN_IMAGE; IN_CROSS] THEN X_GEN_TAC `c:I->num` THEN DISCH_TAC THEN
  UNDISCH_TAC `(c:I->num) IN C` THEN EXPAND_TAC "G" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_MINOR_ROW_COUNT = prove
 (`!(Ix:I->bool) (C:(I->num)->bool) (l:I->(I)list) i.
     FINITE C /\ tr_tensor_diagonal_list_nodup (l i) /\ ~MEM i (l i) /\ (!j. MEM j (l i) ==> j IN Ix) /\
     (!a b. a IN Ix /\ b IN Ix /\ ~(i = a) /\ ~(i = b) /\ ~(a = b)
            ==> CARD C <= 27 * CARD {c | c IN C /\ c i = 0 /\ c a = 1 /\ c b = 2})
     ==> CARD C * CARD {q | 2 * q + 1 < LENGTH (l i)} <=
         27 * nsum C (\c. CARD (tr_tensor_diagonal_minor_slots c l i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Q = {q | 2 * q + 1 < LENGTH ((l:I->(I)list) i)}` THEN
  SUBGOAL_THEN `FINITE (Q:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_MINOR_SLOTSET_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:I->num. CARD (tr_tensor_diagonal_minor_slots c l i) =
               nsum Q (\q. if c i = 0 /\ c (EL (2 * q) (l i)) = 1 /\ c (EL (2 * q + 1) (l i)) = 2
                           then 1 else 0)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_minor_slots (c:I->num) l i =
                  {q | q IN Q /\ c i = 0 /\ c (EL (2 * q) (l i)) = 1 /\ c (EL (2 * q + 1) (l i)) = 2}`
      SUBST1_TAC THENL
     [EXPAND_TAC "Q" THEN REWRITE_TAC[tr_tensor_diagonal_minor_slots; IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[GSYM NSUM_RESTRICT_SET] THEN ASM_SMT_TAC[CARD_EQ_NSUM; FINITE_SUBSET];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o rand o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC LE_TRANS `nsum (Q:num->bool) (\q. CARD (C:(I->num)->bool))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NSUM_CONST] THEN MESON_TAC[MULT_SYM; LE_REFL]; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:num` THEN EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM NSUM_RESTRICT_SET; GSYM CARD_EQ_NSUM; FINITE_RESTRICT] THEN
  ASM_SMT_TAC[MEM_EL; TR_TENSOR_DIAGONAL_ROUTE_NODUP_EL_INJ]);;

let TR_TENSOR_DIAGONAL_MAP_MINOR_LENGTH_BOUND = prove
 (`!(Ix:I->bool) s l k.
     FINITE Ix /\ s SUBSET Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_list_nodup (l i)) /\
     (!i j. i IN Ix /\ MEM j (l i) ==> j IN Ix) /\
     (!i. i IN Ix ==> ~MEM i (l i)) /\
     (!i. i IN Ix /\ ~(i IN s) ==> l i = []) /\
     tr_tensor_diagonal_map_minor_low_rank Ix l k
     ==> nsum Ix (\i. LENGTH (l i)) <= 200 * (CARD s + k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (s:I->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `C = {c:I->num | (!x. x IN Ix ==> c x IN {m | m < 3}) /\ (!x. ~(x IN Ix) ==> c x = 0)}` THEN
  SUBGOAL_THEN `FINITE (C:(I->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD (C:(I->num)->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `\x:I. 0` THEN
    EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum (Ix:I->bool) (\i. CARD {q | 2 * q + 1 < LENGTH ((l:I->(I)list) i)}) <= 27 * (2 * CARD (s:I->bool) + k)`
   ASSUME_TAC THENL
   [SUBGOAL_THEN
     `CARD (C:(I->num)->bool) * nsum (Ix:I->bool) (\i. CARD {q | 2 * q + 1 < LENGTH ((l:I->(I)list) i)}) <=
      CARD C * (27 * (2 * CARD (s:I->bool) + k))` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[LE_MULT_LCANCEL]] THEN
    TRANS_TAC LE_TRANS
     `nsum (Ix:I->bool) (\i. 27 * nsum (C:(I->num)->bool) (\c. CARD (tr_tensor_diagonal_minor_slots c l i)))` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_MINOR_ROW_COUNT THEN EXISTS_TAC `Ix:I->bool` THEN ASM_SIMP_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MINOR_COLOR_COUNT THEN
      EXISTS_TAC `Ix:I->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[NSUM_LMUL] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o rand o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC LE_TRANS `27 * (CARD (C:(I->num)->bool) * (2 * CARD (s:I->bool) + k))` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LE_MULT_LCANCEL; NSUM_BOUND; TR_TENSOR_DIAGONAL_MINOR_SLOT_BOUND];
      REWRITE_TAC[MULT_AC; LE_REFL]];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `nsum (s:I->bool) (\i. 2 * CARD {q | 2 * q + 1 < LENGTH ((l:I->(I)list) i)} + 1)` THEN
  CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `nsum (s:I->bool) (\i. LENGTH ((l:I->(I)list) i))` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[NSUM_SUPERSET; LENGTH];
      MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MINOR_SLOTSET_CARD]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD; NSUM_LMUL; NSUM_CONST] THEN
  ASM_SMT_TAC[NSUM_SUBSET_SIMPLE]);;

let TR_TENSOR_DIAGONAL_SPARSE_GENUS_ASSEMBLY_STEP = prove
 (`!(V:num->bool) G k.
     FINITE V /\ tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_map_limited V G k
     ==> tr_tensor_diagonal_map_sparse V G k`,
  REWRITE_TAC[tr_tensor_diagonal_map_sparse] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Ix = IMAGE (p:num->num) V UNION s` THEN
  SUBGOAL_THEN `FINITE (Ix:num->bool) /\ s SUBSET Ix /\ (!v. v IN V ==> (p:num->num) v IN Ix)`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Ix" THEN
    SIMP_TAC[FINITE_UNION; FINITE_IMAGE; ASSUME `FINITE (V:num->bool)`; ASSUME `FINITE (s:num->bool)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `k:num`; `Ix:num->bool`; `p:num->num`; `s:num->bool`]
    TR_TENSOR_DIAGONAL_MAP_MINOR_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:num->(num)list` STRIP_ASSUME_TAC) THEN
  TRANS_TAC LE_TRANS `nsum (Ix:num->bool) (\i. LENGTH ((l:num->(num)list) i))` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `tr_tensor_diagonal_map_arcs V G (p:num->num) s =
                  {z:num#num | FST z IN Ix /\ SND z IN set_of_list ((l:num->(num)list) (FST z))}`
      SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SET_OF_LIST] THEN
     ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_ARCS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Ix:num->bool`; `\i. set_of_list ((l:num->(num)list) i)`] TR_TENSOR_DIAGONAL_MINOR_CARD_DEP) THEN
    ASM_SMT_TAC[FINITE_SET_OF_LIST; NSUM_LE; CARD_SET_OF_LIST_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_MINOR_LENGTH_BOUND THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i j. i IN Ix /\ MEM j ((l:num->(num)list) i) ==> i IN s /\ j IN s /\ ~(i = j)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_ARCS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SET_OF_LIST_EQ_EMPTY; EXTENSION; IN_SET_OF_LIST; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_SPARSE_GENUS_ANY = prove
 (`!(V:A->bool) G k.
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_limited V G k
     ==> tr_tensor_diagonal_map_sparse V G k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJ TR_TENSOR_DIAGONAL_SPARSE_GENUS_ASSEMBLY_STEP) THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:A->num` (X_CHOOSE_TAC `e':num->A`) o
    MATCH_MP TR_TENSOR_DIAGONAL_DSPEC_FINITE_EQUIV) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSPEC_SPARSE_BACK; FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_MAP_RENAME;
    TR_TENSOR_DIAGONAL_DSPEC_LIMITED_RENAME]);;

let TR_TENSOR_DIAGONAL_MAP_PANEL_SPARSE = prove
 (`!b (V:A->bool) G terminal.
     FINITE V /\ tr_tensor_diagonal_map_panel b V G terminal
     ==> tr_tensor_diagonal_map_sparse V G 0`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SPARSE_GENUS_ANY; tr_tensor_diagonal_map_panel;
    TR_TENSOR_DIAGONAL_MAP_PANEL_LIMITED]);;

