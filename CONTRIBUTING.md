# Corrections and new results

## Reporting a problem

Please open an issue if you find a mistake or an earlier answer to one of the questions. Name the result, and the step or the reference.

## Adding a result

Only finished results are listed. Work in progress stays out of this repository.

1. Copy `template/` to `results/<name>/`. Use a short name in lower case with hyphens that describes the mathematics, such as `spread-one-simple-group`.
2. Fill in the folder's `README.md` and delete any section or table row that does not apply.
3. Add the files, using the names below.
4. Add a row to the table in the main `README.md`, linking to the folder.

### What goes in a folder

| Path | Needed? | What it is |
|---|---|---|
| `README.md` | always | the question, the answer, how far it has been checked, and credits |
| `paper.pdf`, `paper.tex` | a paper or `proof.md` is needed | the paper and its source |
| `proof.md` | a paper or `proof.md` is needed | the proof in Markdown |
| `checks/` | optional | scripts that test the result, with the commands to run them in the README |
| `lean/` | optional | the Lean proof |

Each folder stands on its own, so it can be read, archived or moved to its own repository without the others. Nothing in one folder should depend on a file in another.

### Lean proofs

Each `lean/` folder is a separate Lake project with its own `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`. That way a result keeps building with the versions it was checked with, whatever later results use. Put the final statement and its definitions in one short file, so that a reader can see what was proved. The [`lean/` folder of the spread-one repository](https://github.com/purritolover/spread-one-simple-group/tree/main/lean) is an example.

GitHub refuses files over 100 MB. Large certificates go in a release, with their SHA-256 in the README.

### Before listing a result

- The README names the source of the question and quotes or restates it accurately.
- Earlier work is credited, and the README gives the date of the last search for an earlier answer.
- The status says what was checked, by whom or by what, and what was not. "Checked in Lean" is used only when a clean build passes, there is no `sorry`, and the final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. If only part of the result is checked, the README and the main table both say which part.
- The README says what the AI did and what August Norman did.
- The commands in the README have been run as written.
- There are no private notes, email addresses or local file paths in the folder.

### Checks by another AI model

If a different AI model from the one that found the proof has audited the complete proof and found no error, add this to the last column of the main table, after "No" or "Yes": "A separate AI† has checked and validated this proof". The mark stands for the model, and a note directly under the table names it:

| Mark | Model |
|---|---|
| † | GPT-6.3 Astra (OpenAI) |

Give each further model its own mark, such as ‡ or \*, and add it to this list and under the table. Use the same mark for the same model in every row. Record the audit in the result's own README, under Status, with the commit that was audited. A second session of the model that found the proof does not get a mark.

### Keeping it up to date

When the status of a result changes, update both its own README and the main table.
