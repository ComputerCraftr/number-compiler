theory Comma_CRT_Guarded_Verifier
  imports Comma_CRT_Summary_Interface.Comma_CRT_Summary_Interface
    Comma_CRT_Selector_Coverage.Comma_CRT_Selector_Coverage
begin

text \<open>The checker composes theorems over whole guarded clock products.
A local split opens one coordinate, and a crossing pulls back the receiving
guard before using either its height or its terminal label.\<close>

fun comma_crt_choose ::
  "nat \<Rightarrow> (nat set \<times> (comma_summary_clock \<Rightarrow> 'a option)) list \<Rightarrow>
    comma_summary_clock \<Rightarrow> 'a option" where
  "comma_crt_choose axis [] c = None"
| "comma_crt_choose axis ((allowed, read)#edges) c =
    (if comma_crt_axis c axis \<in> allowed then read c else comma_crt_choose axis edges c)"

lemma comma_crt_choose_hit:
  assumes "\<exists>(m,f)\<in>set edges. comma_crt_axis c axis \<in> m"
    and "\<And>m f. (m,f) \<in> set edges \<Longrightarrow> comma_crt_axis c axis \<in> m
      \<Longrightarrow> f c = expected"
  shows "comma_crt_choose axis edges c = expected"
  using assms
proof (induction edges)
  case Nil
  then show ?case by simp
next
  case (Cons entry rest)
  obtain m read where entry: "entry = (m,read)" by (cases entry) simp
  show ?case
  proof (cases "comma_crt_axis c axis \<in> m")
    case True
    have "read c = expected" by (rule Cons.prems(2)[OF _ True]) (simp add: entry)
    then show ?thesis using True by (simp add: entry)
  next
    case False
    have hit: "\<exists>(m,f)\<in>set rest. comma_crt_axis c axis \<in> m"
      using Cons.prems(1) False by (simp add: entry)
    have tail: "\<And>m f. (m,f) \<in> set rest \<Longrightarrow> comma_crt_axis c axis \<in> m
        \<Longrightarrow> f c = expected"
      by (rule Cons.prems(2)) auto
    have tail_eq: "comma_crt_choose axis rest c = expected"
    proof (rule Cons.IH)
      show "\<exists>(m,f)\<in>set rest. comma_crt_axis c axis \<in> m" by (rule hit)
    next
      fix m f assume "(m,f) \<in> set rest" "comma_crt_axis c axis \<in> m"
      then show "f c = expected" by (rule tail)
    qed
    show ?thesis using tail_eq False by (simp add: entry)
  qed
qed

lemma comma_crt_child_intro:
  assumes "c \<in> comma_crt_box masks" "axis < 4" "comma_crt_axis c axis \<in> m"
  shows "c \<in> comma_crt_child masks axis m"
  using assms by (auto simp: comma_crt_child_def comma_crt_box_def nth_list_update split: if_splits)

lemma comma_crt_choose_box:
  assumes axis: "axis < 4"
    and cover: "masks ! axis \<subseteq> \<Union>(fst ` set edges)"
    and children: "\<And>m read c. (m,read) \<in> set edges
      \<Longrightarrow> c \<in> comma_crt_child masks axis (m \<inter> masks ! axis) \<Longrightarrow> read c = wanted c"
    and inside: "c \<in> comma_crt_box masks"
  shows "comma_crt_choose axis edges c = wanted c"
proof (rule comma_crt_choose_hit)
  have lane: "comma_crt_axis c axis \<in> masks ! axis"
    using inside axis by (auto simp: comma_crt_box_def)
  have "comma_crt_axis c axis \<in> \<Union>(fst ` set edges)"
    by (rule subsetD[OF cover lane])
  then obtain edge where edge: "edge \<in> set edges" "comma_crt_axis c axis \<in> fst edge"
    by blast
  obtain m read where pair: "edge = (m,read)" by (cases edge) simp
  show "\<exists>(m,f)\<in>set edges. comma_crt_axis c axis \<in> m"
    using edge unfolding pair by auto
  fix m read assume edge: "(m,read) \<in> set edges" and selected: "comma_crt_axis c axis \<in> m"
  show "read c = wanted c"
  proof (rule children[OF edge])
    have lane: "comma_crt_axis c axis \<in> masks ! axis"
      using inside axis by (auto simp: comma_crt_box_def)
    show "c \<in> comma_crt_child masks axis (m \<inter> masks ! axis)"
      using selected lane by (intro comma_crt_child_intro[OF inside axis]) simp
  qed
qed

lemma comma_crt_full_clock_box:
  "comma_crt_box [{..<4}, {..<3}, {..<7}, {..<11}] = Collect comma_summary_clock_admitted"
  by (auto simp: comma_crt_box_def comma_crt_all_four comma_crt_axis_def
    comma_summary_clock_admitted_def split: prod.splits)

lemma comma_crt_next_clock_shift:
  "comma_crt_shifted_clock 1 c = comma_summary_clock_next c"
proof -
  have nat_step: "nat (int n + 1) = Suc n" for n
    by (simp only: of_nat_Suc[symmetric] nat_int)
  show ?thesis by (cases c)
    (simp add: comma_crt_shifted_clock_def comma_crt_shifted_axis_def
      comma_crt_axis_def comma_summary_clock_next_def nat_mod_distrib nat_step split: prod.splits)
qed

lemma comma_crt_summary_stop_region:
  assumes control: "\<And>c. c \<in> comma_crt_box masks \<Longrightarrow>
      control c x = Comma_Summary_Stop label"
    and local_read: "\<And>c. c \<in> comma_crt_box masks \<Longrightarrow> summary c x = (0,label)"
    and inside: "c \<in> comma_crt_box masks"
  shows "comma_summary_graph_step control summary c x"
  using control[OF inside] local_read[OF inside] by (simp add: comma_summary_graph_step_def)

lemma comma_crt_summary_cross_region:
  assumes target: "y \<in> set comma_offset_representatives"
    and control: "\<And>c. c \<in> comma_crt_box masks \<Longrightarrow>
      control c x = Comma_Summary_Cross y"
    and local_read: "\<And>c. c \<in> comma_crt_box masks \<Longrightarrow>
      summary c x = (Suc height,label)"
    and receiver: "\<And>d. d \<in> comma_crt_box receiving \<Longrightarrow>
      summary d y = (height,label)"
    and len: "length receiving = 4"
    and transport: "comma_crt_box masks \<subseteq> comma_crt_box (comma_crt_shifted_masks 1 receiving)"
    and inside: "c \<in> comma_crt_box masks"
  shows "comma_summary_graph_step control summary c x"
proof -
  have shifted_membership: "c \<in> comma_crt_box (comma_crt_shifted_masks 1 receiving)"
    by (rule subsetD[OF transport inside])
  have pullback: "c \<in> vimage (comma_crt_shifted_clock 1) (comma_crt_box receiving)"
    using shifted_membership by (simp only: comma_crt_shift_box_axes[OF len])
  have in_receiver: "comma_summary_clock_next c \<in> comma_crt_box receiving"
    using pullback by (simp only: vimage_eq comma_crt_next_clock_shift)
  show ?thesis
    using target control[OF inside] local_read[OF inside] receiver[OF in_receiver]
    by (simp add: comma_summary_graph_step_def)
qed

lemma comma_crt_source_move:
  assumes "comma_finite_step (r mod 924) source = move"
  shows "comma_summary_chart_control r source =
    (case move of
       Comma_Next target \<Rightarrow>
         if comma_round_crossing source target then Comma_Round_Cross target
         else comma_summary_chart_control r target
     | Comma_Fork a d \<Rightarrow> Comma_Round_Fork a d
     | Comma_Landmine d \<Rightarrow> Comma_Round_Landmine d
     | Comma_Invalid \<Rightarrow> Comma_Round_Invalid)"
  by (subst comma_summary_chart_control.simps) (simp only: assms)

lemma comma_crt_source_entry:
  fixes f d x h residue :: nat
  assumes sector: "1 \<le> f" "f \<le> 9" and offset: "x \<le> 98"
    and period: "P = comma_finite_period f (x mod 10)" "P > 0"
    and selected: "comma_crt_entry_selector P (comma_cyclotomic_clock_of (r mod 924)) d = residue"
    and child: "h = 1 + comma_finite_guard_extra f + nat
      ((int residue - int x - int (1 + comma_finite_guard_extra f)) mod int P)"
  shows "comma_summary_chart_control r (Comma_Entry f d x) =
    comma_summary_chart_control r (Comma_Near f d h)"
proof -
  have room: "comma_finite_headroom f (r mod 924) d x = h"
    using comma_crt_entry_headroom_exact[OF sector, of "r mod 924" d x]
      selected child period(1) by simp
  have move: "comma_finite_step (r mod 924) (Comma_Entry f d x) =
      Comma_Next (Comma_Near f d h)"
    using sector offset period room by (simp add: comma_entry_control_formula)
  show ?thesis using comma_crt_source_move[OF move]
    by (simp add: comma_round_crossing_def)
qed

lemma comma_crt_source_near:
  assumes step: "comma_finite_step 0 (Comma_Near f d h) = move"
  shows "comma_summary_chart_control r (Comma_Near f d h) =
    (case move of
       Comma_Next target \<Rightarrow>
         if comma_round_crossing (Comma_Near f d h) target then Comma_Round_Cross target
         else comma_summary_chart_control r target
     | Comma_Fork a delta \<Rightarrow> Comma_Round_Fork a delta
     | Comma_Landmine delta \<Rightarrow> Comma_Round_Landmine delta
     | Comma_Invalid \<Rightarrow> Comma_Round_Invalid)"
proof -
  have "comma_finite_step (r mod 924) (Comma_Near f d h) = move"
    using step by (simp only: comma_near_control_formula)
  then show ?thesis by (rule comma_crt_source_move)
qed

definition comma_crt_near_increment :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_crt_near_increment f H =
    (let d = (10 - H mod 10) mod 10; low = 10*d + f in
      if f < 9 then
        (if H > low+1 then low else if H = low+1 then 0 else low+1)
      else if H > 10*d+9 then 10*d+9
      else if H \<le> 10*d+1 then 10*d+1 else 0)"

lemma comma_crt_near_increment_exact:
  fixes p f delta H :: nat
  assumes f: "1 \<le> f" "f \<le> 9" and exp: "5 \<le> p"
    and headroom: "1 \<le> H" "H \<le> 540"
    and step: "comma_finite_step (p mod 924) (Comma_Near f delta H) = Comma_Next next"
  shows "comma_chart_value p next =
    comma_chart_value p (Comma_Near f delta H) + comma_crt_near_increment f H"
proof -
  let ?k = "comma_chart_value p (Comma_Near f delta H)"
  have sector: "comma_sector f (p+delta) ?k"
    by (rule comma_near_chart_checked_sector[OF f exp headroom])
  have head: "comma_headroom f (p+delta) ?k = H"
    by (rule comma_near_chart_headroom[OF sector]) simp_all
  have total: "?k + H = (f+1) * 10^(p+delta)"
    using comma_sector_headroom[OF sector] head by simp
  have digit: "?k mod 10 = (10-H mod 10) mod 10"
    using total exp by (intro comma_near_chart_digit[OF total]) simp
  have observed: "comma_large_children f (p+delta) ?k =
      [?k + comma_crt_near_increment f H]"
    using f head digit step
    by (cases "f < 9"; auto simp: comma_large_children_def comma_crt_near_increment_def
      comma_near_control_formula Let_def split: if_splits)
  show ?thesis
    using observed comma_near_chart_next_literal(3)[OF f exp headroom step] by simp
qed

ML \<open>
  val guarded = @{thms comma_crt_choose_box comma_crt_full_clock_box
    comma_crt_next_clock_shift comma_crt_summary_stop_region comma_crt_summary_cross_region
    comma_crt_source_move comma_crt_source_entry comma_crt_source_near comma_crt_near_increment_exact};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "guarded CRT decision and output transport" guarded;
\<close>

ML_file "crt_proposal.ML"

ML \<open>
  local
    open Comma_CRT_Proposals
    val input = XML.parse
      ("<array><array><string>residue</string><int>11</int></array>" ^
       "<array><string>residue</string><int>13</int></array>" ^
       "<array><string>branch</string><int>0</int><array>" ^
       "<array><int>3</int><int>0</int></array>" ^
       "<array><int>12</int><int>1</int></array></array></array></array>")
    val Items data = decode input
    val read = Thm.term_of (#read (get (materialize @{context} 3 data) 2))
    fun checked c expected =
      let
        val equation = HOLogic.mk_Trueprop (HOLogic.mk_eq (read $ c, expected))
      in
        Goal.prove @{context} [] [] equation
          (fn {context,...} =>
            simp_tac (context |> Simplifier.add_simps
              @{thms comma_crt_choose.simps comma_crt_axis_def}) 1)
      end
    val traces = [checked @{term "(1,0,0,0) :: comma_summary_clock"} @{term "Some (11::nat)"},
      checked @{term "(3,0,0,0) :: comma_summary_clock"} @{term "Some (13::nat)"}]
    val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
      "typed CRT proposal parser" traces
    fun rejected left right =
      let
        val mutated = take 2 data @
          [Items [String "branch", Number 0,
            Items [Items [Number left,Number 0], Items [Number right,Number 1]]]]
      in
        (case Exn.capture (materialize @{context} 3) mutated of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT proposal accepted an invalid clock partition")
      end
    val _ = rejected 7 12
    val _ = rejected 1 12
  in
    val _ = ()
  end
\<close>

ML_file "crt_source_chart_check.ML"
ML_file "crt_proposal_smoke.ML"

end
