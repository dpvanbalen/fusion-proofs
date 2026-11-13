# Agda Verification Rules

You are working in an Agda repository. Follow this loop strictly for every task:

1. **Edit:** Make small, incremental changes to the `.agda` files.
2. **Verify:** Immediately run `agda --library-file=./libraries fusion.agda` in the terminal after every edit.
3. **Iterate:** Read the exact compiler output. If there are type errors, fix them and run `agda` again.
4. **Completion:** Do not stop or declare success until `agda` exits with code `0` and zero warnings.
5. You do not need to fix every hole, only those that the current task asks you to.
6. Unless specifically instructed otherwise, don't change the language definitions (roughly all datatype definitions before the interpreters section).