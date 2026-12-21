# Release steps

How to cut a release of nocap-ts, for an agent doing it from start to end. A release is
a pushed tag `v<version>`; [`release.yml`](../.github/workflows/release.yml) does the
building and publishing. What is left to you is the version, the tag, and the post.

Do it only when the maintainer asks for a release. It publishes to npm, which cannot be
taken back: a version that is published once can never be published again.

## 1. Before

- Everything that goes into the release is merged into `main`, and the CI run on the
  last commit of `main` passed:

      git fetch origin
      gh run list --branch main --limit 5

- Pick the version, from the last tag (`gh release list --limit 3`):
  - **minor** (`0.4.0` → `0.5.0`): what users can write or prove changed, a new command,
    or a soundness fix.
  - **patch** (`0.4.0` → `0.4.1`): a new option, a smaller fix, docs.
  - **prerelease** (`0.5.0-rc.1`): anything with a `-` goes to npm's `next` tag and is
    marked a prerelease on GitHub; `latest` stays where it is.
- See what changed since the last release, for the post:

      git log --oneline --first-parent v<last>..origin/main
      gh pr view <number> --json body -q .body     # for each merged PR

## 2. The version

The version lives in `package.json` only; `nocap-ts version` reads it from there.
Work from `main` as it is on GitHub:

    git switch --detach origin/main
    # set "version" in package.json to the new one, and nothing else
    bun test                        # all pass; one test checks `version` against package.json
    bun src/main.ts version         # prints the new version

Commit it and push it straight to `main`. This is the one change that does not go
through a pull request:

    git commit -am "Release <version>"
    git push origin HEAD:main

## 3. The tag

    git tag v<version>
    git push origin v<version>

The tag must be `v` and the version in `package.json` exactly, or the workflow stops at
its first step. Pushing it starts the release run:

    gh run list --workflow release.yml --limit 3
    gh run watch <id> --exit-status

It takes 5 to 10 minutes, longer when the runners are busy. Every job must pass:

- `Test and build`: the type check, all tests, six binaries and the npm package, which
  is installed into an empty project and run on Bun and on Node.
- `Formal`: the Lean proof and the comparison of the kernel with it.
- `Node 24`, `25` and `26`: the npm package on each.
- `Run the ... binary`, once for each platform: each binary checks the examples on its own system.
- `Publish the GitHub Release`, with the binaries, `SHA256SUMS` and notes that GitHub
  makes up, which the next step replaces.
- `Publish to npm`, with the `NPM_TOKEN` secret.

The runners are shared with the other repositories of `ai-2070`. When the release run
waits in the queue, say so to the maintainer; cancel runs of another repository only
when they ask you to.

### When the run fails

- **Before anything is published** (a test, the build, a binary, Lean): fix it on a
  branch, through a pull request. Then move the tag to the fixed commit and push it
  again:

      git push origin :refs/tags/v<version>     # delete it on GitHub
      git tag -f v<version> <fixed commit>
      git push origin v<version>

- **After npm published it:** the version is gone for good. Do not move the tag. Fix it,
  and release the next patch version.
- **Only the GitHub Release failed:** run the `gh release create` line of the workflow by
  hand, with the files that the run uploaded (`gh run download <id> -n release`).

## 4. The post

Replace the notes that GitHub made with a post written for the release:

    gh release edit v<version> --title "nocap-ts <version>: <a few words>" --notes-file post.md

Read the posts of the last two releases first (`gh release view v<last> --json body -q .body`)
and write this one the same way:

- **Title**: `nocap-ts <version>: <a short quip>`, as in "works on my codebase", "it
  catches", "trust issues".
- **Opening**: a greentext in a code block, six to ten lines starting with `>`, that tells
  the problem the release solves and ends with the release dropping.
- **First line**: in bold, `**nocap-ts checks mathematical proofs about your TypeScript.**`, then
  one or two sentences on what this release adds to the last one.
- **A worked example**, for a minor release: the code, the law and the proof, each in a
  `ts` block, then what `check` says, and what it says when the code has a bug.
  Run every example with `bun src/main.ts check` in a scratch folder before it goes in,
  and say only what the tool really printed. If the search or `test` does not find the
  bug, do not write that it does.
- **What's new**: a section per theme, with bullets that start with the feature in bold.
- **Upgrading from <last>**: the `npx skills add ai-2070/nocap-ts` and
  `npm install -D nocap-ts@latest` lines; a soundness bug that the last release had, first,
  with what it got wrong and which laws it touched; and when `src/calculus-id.ts` changed
  since the last tag (`git diff v<last> -- src/calculus-id.ts`), that `--against` refuses a
  report saved with the old one, so it has to be saved again.
- **The fine print, also nocap**: what is still not read, what is tested and not proved,
  what the Lean proof covers and whether it changed.
- **Links**: the threat model and `SECURITY.md`, pinned to the tag
  (`https://github.com/ai-2070/nocap-ts/blob/v<version>/docs/THREAT_MODEL.md`).
- **Downloads**: the paragraph of the last post, unchanged: six platforms, no Bun or Node
  needed, `SHA256SUMS`, and `xattr -d com.apple.quarantine nocap-ts` for macOS.
- **Closing**: a greentext of three lines ending in "no cap", then
  `**Full changelog**: https://github.com/ai-2070/nocap-ts/compare/v<last>...v<version>`.

Keep to what users can do and see. Never name or quote a private codebase that the tool
was tried on, its functions, or figures from it: the post is public.

A patch release gets a shorter post: the greentext, the first line, a section per change,
upgrading, downloads, closing.

## 5. After

- npm takes one to three minutes to show it:

      npm view nocap-ts dist-tags --prefer-online     # latest is the new version

- The release is marked `Latest`, with seven files: six binaries and `SHA256SUMS`:

      gh release view v<version> --json isDraft,assets -q '"draft=\(.isDraft) files=\(.assets|length)"'

- Tell the maintainer the release URL, that every job passed, and when npm showed it.

## Checklist

1. `main` is merged and green.
2. Version picked; `package.json` set; `bun test` passes; `Release <version>` pushed to `main`.
3. Tag `v<version>` pushed; every job of the release run passed.
4. Post written in the style of the last two, every example run, nothing private in it;
   title and notes set with `gh release edit`.
5. npm shows the version as `latest`; the GitHub Release is `Latest` with seven files.
