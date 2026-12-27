(* ========================================================================= *)
(* Three definitions on Dirichlet characters and a lemma on nomes.           *)
(* primind M alpha chooses a pair (u,psi) with u dividing M and psi a        *)
(* primitive character mod u (primchar of FLT/mf_newform_tools.ml) such that *)
(* alpha a = psi a for a coprime to M and alpha a = 0 otherwise.             *)
(* dmul G chr m is chr(m DIV G) if G divides m and 0 otherwise.              *)
(* ju N ((g1,a1),(g2,a2),(c1,c2)) is the first component of                  *)
(* primind (N DIV g1) a1.                                                    *)
(* QNOME_1_POW: for N nonzero, nome 1 z is the N-th power of nome N z.       *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 80 theorems of this file are kept.   *)

needs "FLT/mf_eisconst.ml";;
let mf_eisbasis_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The choice of a primitive character that induces a given character.       *)
(* ------------------------------------------------------------------------- *)

let primind = new_definition
 `primind M (alpha:num->complex) =
    @p. FST p divides M /\ primchar (FST p) (SND p) /\
        !a. alpha a = if coprime(a,M) then SND p a else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* The dilate of a character by G, and the first component of primind at an  *)
(* index.                                                                    *)
(* ------------------------------------------------------------------------- *)

let dmul = new_definition
 `dmul G (chr:num->complex) m = if G divides m then chr(m DIV G) else Cx(&0)`;;

let ju = define
 `ju N ((g1:num,a1:num->complex),(g2:num,a2:num->complex),
        (c1:num,c2:num)) = FST(primind (N DIV g1) a1)`;;

(* ------------------------------------------------------------------------- *)
(* The nome nome (&1) z is the N-th power of nome (&N) z.                    *)
(* ------------------------------------------------------------------------- *)

let QNOME_1_POW = prove
 (`!N z. ~(N = 0) ==> nome (&1) z = nome (&N) z pow N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N] THEN
  AP_TERM_TAC THEN UNDISCH_TAC `~(N = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

the_interface := mf_eisbasis_saved_interface;;
