theory Double_Reverse_Seed196_Trace
  imports Double_Reverse_Seed89_Transfer.Double_Reverse_Seed89_Transfer
begin

text \<open>The return proof already covers every future block. For packaging
we need the ordered digits of one period. Follow the same cover action,
requiring agreement before projecting a word. No phase table is assumed.\<close>

definition rail4_read where
  "rail4_read i = rail_digit True 152
     ((reflected_physical_word 2 ^^ (3016+i)) [6,9,1]) (3016+i)"

definition rail4_head where
  "rail4_head k U = aperture_signature_word
     (aperture_emission_signature (hd (U ! 0))) (rail4_port k)"

fun rail4_trace :: "nat \<Rightarrow> nat \<Rightarrow> rail4_lists \<Rightarrow> nat list option" where
  "rail4_trace 0 k U = Some []"
| "rail4_trace (Suc n) k U = (if rail4_agrees U \<and> U ! 0 \<noteq> []
     then map_option (append (rail4_head k U)) (rail4_trace n (Suc k) (rail4_next k U))
     else None)"

lemma rail4_trace_sound:
  assumes run: "rail4_run k 0 rail4_initial = Some U"
    and trace: "rail4_trace n k U = Some ds"
  shows "map rail4_read [4*k..<4*(k+n)] = ds"
  using assms
proof (induction n arbitrary: k U ds)
  case 0 then show ?case by simp
next
  case (Suc n)
  obtain ys where ok: "rail4_agrees U" and ne: "U ! 0 \<noteq> []"
    and tail: "rail4_trace n (Suc k) (rail4_next k U) = Some ys"
    and ds: "ds = rail4_head k U @ ys"
    using Suc.prems(2) by (auto split: if_splits option.splits)
  have agree: "list_all (\<lambda>w. aperture_signature_word (aperture_emission_signature w)
      (rail4_port k) = rail4_head k U) (U ! 0)"
    using ok hd_in_set[OF ne] unfolding rail4_agrees_def rail4_head_def list_all_iff
    by metis
  have read: "seed196_152_sample k j = rail4_read (4*k+j)" for j
    by (simp only: seed196_152_sample_physical rail4_read_def add.assoc)
  have head: "map rail4_read [4*k..<4*Suc k] = rail4_head k U"
  proof -
    have four: "[4*k..<4*Suc k] = [4*k,4*k+1,4*k+2,4*k+3]"
      using map_add_upt[where n="4*k" and m=4]
      by (simp add: numeral_eq_Suc add.commute)
    show ?thesis using seed196_sparse_observation[OF Suc.prems(1) agree]
      by (simp only: four map.simps read add_0_right)
  qed
  have next: "rail4_run (Suc k) 0 rail4_initial = Some (rail4_next k U)"
    using rail4_run_split[of k 1 0 rail4_initial] by (simp only: Suc.prems(1) add_0_left One_nat_def add_Suc add_0_right Option.bind.simps, simp add: ok)
  have rest: "map rail4_read [4*Suc k..<4*(Suc k+n)] = ys"
    by (rule Suc.IH[OF next tail])
  have split: "[4*k..<4*(k+Suc n)] = [4*k..<4*Suc k] @ [4*Suc k..<4*(Suc k+n)]"
    using upt_add_eq_append[of "4*k" "4*Suc k" "4*n"] by (simp add: distrib_left)
  show ?case by (simp only: split map_append head rest ds)
qed

lemma rail4_trace_join:
  assumes a: "rail4_trace 96 0 rail4_initial = Some xs"
    and mid: "rail4_run 96 0 rail4_initial = Some U"
    and b: "rail4_trace 96 96 U = Some ys"
  shows "map rail4_read [0..<768] = xs @ ys"
proof -
  have first: "map rail4_read [0..<384] = xs"
    using rail4_trace_sound[OF rail4_run.simps(1) a]
    by (simp del: upt.simps)
  have second: "map rail4_read [384..<768] = ys"
    using rail4_trace_sound[OF mid b] by (simp del: upt.simps)
  have split: "[0..<768] = [0..<384] @ [384..<(768::nat)]"
    using upt_add_eq_append[of 0 384 384] by (simp del: upt.simps)
  show ?thesis by (simp only: split map_append first second)
qed

ML \<open>
  val checked = @{thms rail4_trace_sound rail4_trace_join};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted rail observation";
\<close>

local_setup \<open>fn lthy =>
 let
   val ctxt = Local_Theory.target_of lthy
   val mid = @{thm rail4_midpoint}
   val state = (case Thm.term_of (Thm.rhs_of mid) of
       Const (@{const_name Some}, _) $ u => u
     | _ => error "Refused midpoint")
   fun trace t = @{thm meta_eq_to_obj_eq} OF
     [Code_Simp.dynamic_conv ctxt (Thm.cterm_of ctxt t)]
   val first = trace @{term "rail4_trace 96 0 rail4_initial"}
   val second = trace (@{term "rail4_trace 96 96"} $ state)
   val joined = @{thm rail4_trace_join} OF
     [first, @{thm meta_eq_to_obj_eq} OF [mid], second]
   val ss = fold Simplifier.add_simp @{thms append.simps rail4_read_def}
     (put_simpset HOL_basic_ss ctxt)
   val fact = Simplifier.full_simplify ss joined
   val (_,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of fact))
   val _ = if length (HOLogic.dest_list rhs) = 768 andalso
     null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
     then () else error "Missing checked cut 152 export word"
 in snd (Local_Theory.note ((@{binding seed196_cut152_export_word}, []), [fact]) lthy) end\<close>
end
