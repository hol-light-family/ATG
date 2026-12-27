(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the sieve of the syzygy and the     *)
(* search of the boxes. The file states the two results in a form suited to  *)
(* a sieve by residue classes as in Beal/pbeal_search_lemmas.ml and          *)
(* Beal/pbeal_search_tools.ml.                                               *)
(*                                                                           *)
(* Main results:                                                             *)
(*   BEAL_KLEIN_SIEVE_SIFTGOAL: a quadruple (q,h,t,j) in the range of the    *)
(*     sieve with j >= 0, j^2 = rhs(q,h,t) and allowed residues is in the    *)
(*     table of candidates or among the exceptions                           *)
(*   BEAL_KLEIN_SIEVE_BOXGOAL: for every box (A,g,d) of beal_klein_boxes     *)
(*     and every solution u v z no point (x,y,w) with |x|, |y|, |w| <= 100   *)
(*     satisfies the conditions of the search                                *)
(* both proved here from the statements of the two computations,             *)
(*   BEAL_KLEIN_SIEVE_SYZYGY_ROWS  and  BEAL_KLEIN_SIEVE_BOX_PLANES.         *)
(*                                                                           *)
(* The sieve of the syzygy: BEAL_KLEIN_SIEVE_SYZYGY_ROWS. For the 13 * 249 = *)
(* 3,237 rows (q,h) with |q| <= 6, |h| <= 124 and all t in [-163840, 98304)  *)
(* (848,560,128 triples): if (q,h,t) passes the masks and rhs(q,h,t) = j^2   *)
(* with j >= 0 then (q,h,t,j) is in the table of 2491 candidates or among    *)
(* the 6 exceptions. There is no certificate: the table is the output that   *)
(* the search must reproduce. Structure: the masks leave 44,481,646 triples  *)
(* (1,367 rows are empty); rhs is not a square modulo 7, 11, 13, 16, 17,     *)
(* 19, 23, 25, 29, 31, 37, 41, 43, 47, 53 for all but 7,426 of them; of      *)
(* these 1,900 have rhs < 0, 3,029 lie strictly between two consecutive      *)
(* squares and 2,497 are squares, the members of the two lists, each hit     *)
(* once.                                                                     *)
(* The statement is in terms of beal_klein_sieve_syzygy_pt (one t) and       *)
(* beal_klein_sieve_syzygy_row.                                              *)
(*                                                                           *)
(* The search of the boxes: BEAL_KLEIN_SIEVE_BOX_PLANES. For the 21 boxes    *)
(* (A,g,d) and all integer points (x,y,w) with |x|, |y|, |w| <= 100          *)
(* (21 * 201^3 = 170,532,621 points): the point does not satisfy the         *)
(* conditions of BEAL_KLEIN_SIEVE_BOXGOAL for any solution. No certificate.  *)
(* Structure: the quartic beal_klein_iform_q A is not zero modulo 5, 7, 11,  *)
(* 13, 17 at all but 13,405 points; of these 11,533 fail the content test    *)
(* (primitive points up to sign would avoid them), 1,716 have q <> 0, and    *)
(* of the 156 with q = 0, 66 have h = 0, 20 have t9 = 0 and 70 reach the     *)
(* fourth root (14 fourth powers u^4 = z^7 - v^3, all with u = 0 or          *)
(* gcd(u,v) <> 1; 56 strictly between fourth powers).                        *)
(* The statement is in terms of beal_klein_sieve_box_pt (one point) and      *)
(* beal_klein_sieve_box_cls (a class of (x,y) in a plane).                   *)
(*                                                                           *)
(* The statements of the two computations are proved by inference in         *)
(* Beal/beal_klein_sieve_a.ml (the theorem BEAL_KLEIN_SIEVE_SYZYGY_SEARCH)   *)
(* and Beal/beal_klein_sieve_b.ml (the theorem BEAL_KLEIN_SIEVE_BOX_SEARCH), *)
(* which state them with the definitions of this file unfolded; the method   *)
(* (a chain of equivalences along a tree of residue classes, the kills       *)
(* being instances of pooled lemmas) is described in                         *)
(* Beal/beal_klein_sieve_tools.ml. The first search uses classes modulo 4,   *)
(* 20, 60, 240, 1680, 18480 and single t against the primes 13 to 73; the    *)
(* second uses classes of (x,y) modulo 5 and 35 and single points against    *)
(* 11 to 29 and the content (see the headers of the two files for the        *)
(* measured sizes).                                                          *)
(*                                                                           *)
(* Inputs: Beal/beal_klein_params.ml (the tables), Beal/beal_klein_map.ml,   *)
(* Beal/beal_klein_sieve_tools.ml, Beal/beal_klein_sieve_a.ml,               *)
(* Beal/beal_klein_sieve_b.ml.                                               *)
(* Used in Beal/beal_klein_box.ml (BEAL_KLEIN_BOX_EXCLUDE cites              *)
(* BEAL_KLEIN_SIEVE_BOXGOAL) and Beal/beal_klein_initial_global.ml           *)
(* (BEAL_KLEIN_INITIAL_SIFT cites BEAL_KLEIN_SIEVE_SIFTGOAL).                *)
(* Priority: int.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 34 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;
needs "Beal/beal_klein_frame.ml";;
needs "Beal/beal_klein_params.ml";;
needs "Beal/beal_klein_linear.ml";;
needs "Beal/beal_klein_map.ml";;
needs "Beal/beal_klein_sieve_tools.ml";;
needs "Beal/beal_klein_sieve_a.ml";;
needs "Beal/beal_klein_sieve_b.ml";;

prioritize_num();;
prioritize_int();;

(* The statement of the search at one t, on a row.                           *)

let beal_klein_sieve_syzygy_pt = new_definition
 `beal_klein_sieve_syzygy_pt (q:int) (h:int) (t:int) <=>
        !j. &0 <= j /\ j pow 2 = beal_klein_iinvdata_rhs q h t /\
          beal_klein_allowed q h t
            ==> MEM (q,h,t,j) beal_klein_candidates \/ MEM (q,h,t,j)
              beal_klein_exceptions`;;

let beal_klein_sieve_syzygy_row = new_definition
 `beal_klein_sieve_syzygy_row (q:int) (h:int) <=>
        !t. -- &163840 <= t /\ t < &98304 ==> beal_klein_sieve_syzygy_pt q h
          t`;;

(* The rows give the goal.                                                   *)

let BEAL_KLEIN_SIEVE_SYZYGY_SOUND = prove
 (`(!q h. abs q <= &6 /\ abs h <= &124 ==> beal_klein_sieve_syzygy_row q h)
   ==> !(q:int) (h:int) (t:int) (j:int).
                abs q <= &6 /\ abs h <= &124 /\
                -- &163840 <= t /\ t < &98304 /\ &0 <= j /\
                j pow 2 = beal_klein_iinvdata_rhs q h t /\
                beal_klein_allowed q h t
                ==> MEM (q,h,t,j) beal_klein_candidates \/
                    MEM (q,h,t,j) beal_klein_exceptions`,
  ASM_SIMP_TAC[beal_klein_sieve_syzygy_row; beal_klein_sieve_syzygy_pt]);;

(* From BEAL_KLEIN_SIEVE_SYZYGY_SEARCH of Beal/beal_klein_sieve_a.ml.        *)

let BEAL_KLEIN_SIEVE_SYZYGY_ROWS = prove
 (`!q h. abs q <= &6 /\ abs h <= &124 ==> beal_klein_sieve_syzygy_row q h`,
  REWRITE_TAC[beal_klein_sieve_syzygy_row; beal_klein_sieve_syzygy_pt] THEN
  ACCEPT_TAC BEAL_KLEIN_SIEVE_SYZYGY_SEARCH);;

(* The goal of the sieve of the syzygy.                                      *)

let BEAL_KLEIN_SIEVE_SIFTGOAL = prove
 (`!(q:int) (h:int) (t:int) (j:int).
                abs q <= &6 /\ abs h <= &124 /\
                -- &163840 <= t /\ t < &98304 /\ &0 <= j /\
                j pow 2 = beal_klein_iinvdata_rhs q h t /\
                beal_klein_allowed q h t
                ==> MEM (q,h,t,j) beal_klein_candidates \/
                    MEM (q,h,t,j) beal_klein_exceptions`,
  ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_SYZYGY_SOUND; BEAL_KLEIN_SIEVE_SYZYGY_ROWS]);;

(* ------------------------------------------------------------------------- *)
(* The search of the boxes.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The statement of the search at one point, and on a class of (x,y) in the  *)
(* plane of height w.                                                        *)

let beal_klein_sieve_box_pt = new_definition
 `beal_klein_sieve_box_pt ((A,g,d):beal_klein_iform#int#int)
   ((x,y,w):beal_klein_ivec) <=>
        !u v z. beal_klein_solution u v z /\
                beal_klein_ivec_content (x,y,w) divides d /\
                beal_klein_iform_q A (x,y,w) = &0 /\
                beal_klein_iform_h A (x,y,w) * d pow 2 = z * g pow 3 /\
                beal_klein_iform_t9 A (x,y,w) * d pow 6 = &9 * v * g pow 8
                ==> F`;;

let beal_klein_sieve_box_cls = new_definition
 `beal_klein_sieve_box_cls (b:beal_klein_iform#int#int) (m:num) (cx:int)
   (cy:int) (w:int) <=>
        !x y. abs x <= &100 /\ abs y <= &100 /\
              (x == cx) (mod &m) /\ (y == cy) (mod &m)
              ==> beal_klein_sieve_box_pt b (x,y,w)`;;

(* The planes give the goal.                                                 *)

let BEAL_KLEIN_SIEVE_BOX_SOUND = prove
 (`(!b w. MEM b beal_klein_boxes /\ abs w <= &100 ==> beal_klein_sieve_box_cls
   b 1 (&0) (&0) w)
   ==> !A g d. MEM (A,g,d) beal_klein_boxes
                ==> !(u:int) (v:int) (z:int) (x:int) (y:int) (w:int).
                        beal_klein_solution u v z /\
                        abs x <= &100 /\ abs y <= &100 /\ abs w <= &100 /\
                        beal_klein_ivec_content (x,y,w) divides d /\
                        beal_klein_iform_q A (x,y,w) = &0 /\
                        beal_klein_iform_h A (x,y,w) * d pow 2 =
                        z * g pow 3 /\
                        beal_klein_iform_t9 A (x,y,w) * d pow 6 =
                        &9 * v * g pow 8
                        ==> F`,
  DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC
    THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(A,g,d):beal_klein_iform#int#int`; `w:int`])
    THEN
  ASM_SMT_TAC[beal_klein_sieve_box_cls; INT_CONG_MOD_1;
    beal_klein_sieve_box_pt]);;

(* From BEAL_KLEIN_SIEVE_BOX_SEARCH of Beal/beal_klein_sieve_b.ml.           *)

let BEAL_KLEIN_SIEVE_BOX_PLANES = prove
 (`!b w. MEM b beal_klein_boxes /\ abs w <= &100 ==> beal_klein_sieve_box_cls
   b 1 (&0) (&0) w`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_sieve_box_cls;
              beal_klein_sieve_box_pt; INT_CONG_MOD_1] THEN
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_BOX_SEARCH]);;

(* The goal of the search of the boxes.                                      *)

let BEAL_KLEIN_SIEVE_BOXGOAL = prove
 (`!A g d. MEM (A,g,d) beal_klein_boxes
                ==> !(u:int) (v:int) (z:int) (x:int) (y:int) (w:int).
                        beal_klein_solution u v z /\
                        abs x <= &100 /\ abs y <= &100 /\ abs w <= &100 /\
                        beal_klein_ivec_content (x,y,w) divides d /\
                        beal_klein_iform_q A (x,y,w) = &0 /\
                        beal_klein_iform_h A (x,y,w) * d pow 2 =
                        z * g pow 3 /\
                        beal_klein_iform_t9 A (x,y,w) * d pow 6 =
                        &9 * v * g pow 8
                        ==> F`,
  MATCH_MP_TAC BEAL_KLEIN_SIEVE_BOX_SOUND THEN
  ACCEPT_TAC BEAL_KLEIN_SIEVE_BOX_PLANES);;
