# Editor support

`bin/vjl-lsp` is a language server for programs and their proof files. It runs the Julia
language server (LanguageServer.jl) for `.jl` files and Lean's server (`lake serve` in the
checkout) for `.lean` files, passes their answers through and adds what VJL knows. Like a
proof file it is untrusted: it never gives a verdict, and its `verify` and `check` commands
run `bin/vjl`. To analyse a Julia file with VJL annotations or `#>` lines it loads the file
in a separate Julia process, as `vjl emit` does, which runs the file's top-level code; it
leaves other Julia files to LanguageServer.jl.

```sh
scripts/install.sh --with-lsp --bin-dir ~/.local/bin     # vjl-lsp
scripts/install.sh --with-julia-ls                       # and LanguageServer.jl, pinned
```

The launchers find Julia through juliaup and select its 1.13 channel when the default Julia
is another version, and they bring the checkout's Julia environments up to date when a
`Project.toml` changes. Until the checkout has Lean's packages, the Lean features are off and
`verify` and `check` report the missing packages.

The VS Code extension is in a repository of its own,
[Vjl-Vscode](https://github.com/Verified-Julia/Vjl-Vscode), whose README describes its
installation, its status bar items and its evaluation box. It runs the `bin/vjl-lsp` of a
checkout of this repository.

| In a `.jl` file | |
| --- | --- |
| Diagnostics | The compiler's `unsupported` message at the contract clause, function or line it concerns, and errors raised while loading the program, as you type. |
| Hover | On a function: its contract, docstring, generated Lean (`f.requires`, `f.ensures`, `f.spec`, `f.Claim`) and the `#>` lines that call it. On a `@spec` function: its Lean meaning. On a variable or call: the types Julia infers. On `@requires`, ..., `old`, `result`, `bit`, `lsb_bits`, `slice`, `VjlReal`: the text of this documentation. |
| Evaluation | A line `#> e` evaluates `e` with Julia and with the meaning of contracts in Lean, and shows both in an inlay hint at the end of the line, again after each edit, without saving; hovering the line shows the full table. For a call of a function with a contract, Julia runs the function and both evaluate each `@requires` and `@ensures` on its arguments and result. The hint flags disagreement, as for `#> add(typemax(Int64), 1)` when `add` ensures `result == a + b`: the code wraps, the contract does not. `undefined` marks a contract expression without a value, such as an index out of bounds. In VS Code, the code lens on a `@spec` function or contract (`▶ Check contract on f(…)`) opens a box under the definition that asks for a call of its signature, with the function's name and parentheses filled in and the cursor between them; Enter evaluates it, the box waits for the result and shows the verdict and a table of each clause as written with its Julia and Lean values, Escape closes it, and the newest call shows on top. The code action on a selection evaluates it in such a box at once. *keep as #> line* writes a call into the file. |
| Completion | Contract annotations, contract and loop invariant snippets, `all`, `any`, `count` and `sum` templates, `old`, `result`, the `VJL.Spec` vocabulary and the program's `@spec` functions. |
| Inlay hints | The inferred type of each local variable where it is first assigned. |
| Code lens, actions | The generated module, written to `.lake/gen/Gen/X.lean` as by `vjl gen` and opened in a tab of its own; `verify`; a contract or loop invariant to fill in. |

| In a `.lean` proof file | |
| --- | --- |
| Goals | The server writes the generated module that the proof imports before Lean opens the proof, and when the program is saved it writes the module again and reopens the proof. Once Lean has elaborated the file, a note on `vjl_verify` lists the goals it leaves and counts those without a `case`; its code lens adds `case «name» =>` stubs. |
| Hover | Tactics and commands, with the text of this documentation. A goal name, with its kind, its function and the Julia statement it comes from: the goal's `@L` line, or its loop or contract clause. A loop name, with the compiler's `vjl_loop` template. |
| Definition | From a goal, loop or function name to the Julia source. |
| Completion, actions | The automatic proof (`vjl proof`) for a file without `vjl_program`; the `vjl_loop` template of each loop and the `vjl_spec` of each helper that the file lacks; `case` stubs for open goals; tactics. |

| Initialization option | Environment | Default |
| --- | --- | --- |
| `juliaLanguageServer` | `VJL_LSP_JULIA_LS` | LanguageServer.jl from `lsp/julia-ls` when installed; a command, or `false` for none |
| `leanServer` | `VJL_LSP_LEAN` | `lake serve`, run in the checkout, when its Lean packages are installed; a command, or `false` for none |
| `typeHints` | | `true` |

In a package with a `vjl/` directory, a saved source file is analysed in the package's own
environment, as `vjl emit --package` does, by a Julia process that loads the package once and
stays open: `#>` lines and the evaluation box run the saved file there. When a file under
`src/`, the project or the manifest of the package, or of a package it uses by path, changes,
a new process loads the package again. The proof `vjl/A/b.lean` belongs to `src/A/b.jl`: its
goals, hovers and definitions refer to that file, and the server writes `Gen.P.A.b` before
Lean opens the proof. Every Lean file in `vjl/` sees what `vjl check --package` sees: before
Lean opens it, the server runs `vjl prepare --package`, which writes the generated module and
builds the modules the file imports from the package's `vjl/`, its dependencies' `vjl/` and
`proofs/` into `.lake/editor`, which is on the search path of Lean's server. Saving a Lean
file of the package rebuilds them and reopens its other open proofs; saving a source file does
so when the generated module changed.

Turn off the editor's own Julia and Lean servers. With `leanServer` set to `false`, an
editor can keep its own Lean server, such as the infoview of the Lean extension for VS
Code; the server then gives all of the above except the goals. In Neovim 0.11:

```lua
vim.lsp.config('vjl', { cmd = { 'vjl-lsp' }, filetypes = { 'julia', 'lean' }, root_markers = { 'lakefile.toml' } })
vim.lsp.enable('vjl')
```

`julia test/run.jl lsp` starts the server and checks its answers over stdio;
`julia test/run.jl lsp-julia-ls` does the same with LanguageServer.jl.
