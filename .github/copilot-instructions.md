# Context
This project's goal is to prove that a particular array fusion pass can be implemented correctly (i.e. semantics preserving, and fusing exactly how the Solution demands). It does not prove the correctness of the (existing, not linked, Haskell-based) implementation.
In the current status, the goal is just to fill all the holes, placing an unreasonable burden on the Solution oracle. Once that works, we'll iterate until the Solution oracle is as close as we can get it to the role of the ILP solver in the actual fusion transformation.

# Agda Verification Rules

You are working in an Agda repository. Follow this loop strictly for every task:

1. **Edit:** Make small, incremental changes to the `.agda` files.
2. **Verify:** Immediately run `./typecheck` in the terminal after every edit.
3. **Iterate:** Read the exact compiler output. If there are type errors, fix them and run `./typecheck` again.
4. **Completion:** Do not declare success until `typecheck` exits with zero errors and zero warnings.
5. You do not need to fix every hole, only those that the current task asks you to.
6. Never add 'postulate', 'trustMe', or other tricks to avoid actually proving anything.
7. Unless specifically instructed otherwise, don't change the language definitions (roughly all datatype definitions before the interpreters section).
8. You are allowed to 'give up', with a message explaining what you got stuck on, and what the probable causes are, but only as a last resort. If you are about to give up, try to identify what the next step would be if you continued working on the current task. If you can identify such a step, instruct yourself to take it.
9. Minimize commands that require approval. For example, prefer testing something inside the existing project with ./typecheck over calling agda manually on a temporary file. Don't use python or sed.